#!/usr/bin/env python3
"""
Zero-dependency exact 0-1 MIP Branch-and-Bound + LP-Dual / Farkas Certificate Synthesizer
for Benchmark 4 (28-variable, 5-constraint Clean-Energy Grid Dispatch / Multidimensional Knapsack).

Solves each node's LP relaxation via exact bounded-variable / tableau Simplex in float,
converts duals y >= 0 to exact integer-scaled certificates (D, y) verified bit-identically
to DyadCert.MIPCert's exact integer dual-bound and Farkas checks, and exports
DyadCert/MIPCertData.lean.
"""

import math
import os
import random
import time
from typing import List, Optional, Tuple


def mat_vec_t(A: List[List[int]], y: List[int], n: int) -> List[int]:
    res = [0] * n
    for yi, row in zip(y, A):
        if yi != 0:
            for j in range(n):
                res[j] += yi * row[j]
    return res


def dot_int(u: List[int], v: List[int]) -> int:
    return sum(a * b for a, b in zip(u, v))


def box_min_dot(a: List[int], lb: List[int], ub: List[int]) -> int:
    return sum(aj * lbj if aj >= 0 else aj * ubj for aj, lbj, ubj in zip(a, lb, ub))


def box_max_dot(r: List[int], lb: List[int], ub: List[int]) -> int:
    return sum(rj * ubj if rj >= 0 else rj * lbj for rj, lbj, ubj in zip(r, lb, ub))


def check_farkas_exact(A: List[List[int]], b: List[int], y: List[int], lb: List[int], ub: List[int]) -> bool:
    if any(yi < 0 for yi in y):
        return False
    a = mat_vec_t(A, y, len(lb))
    return dot_int(y, b) < box_min_dot(a, lb, ub)


def check_dual_bound_exact(
    A: List[List[int]], b: List[int], c: List[int], z_star: int, D: int, y: List[int], lb: List[int], ub: List[int]
) -> bool:
    if D <= 0 or any(yi < 0 for yi in y):
        return False
    n = len(c)
    a = mat_vec_t(A, y, n)
    r = [D * cj - aj for cj, aj in zip(c, a)]
    ub_val = dot_int(y, b) + box_max_dot(r, lb, ub)
    return ub_val < D * (z_star + 1)


def solve_lp_node(
    A: List[List[int]], b: List[int], c: List[int], lb: List[int], ub: List[int]
) -> Tuple[str, float, Optional[List[float]], List[float]]:
    """
    Exact-featured Primal Simplex for:
      max  sum_{j in free} c_j x_j + c_fixed
      s.t. sum_{j in free} A_{i,j} x_j <= b_i - sum_{j fixed} A_{i,j} x_j  (m rows)
           0 <= x_j <= 1                                                    (k free vars)
    Uses standard tableau with upper-bound rows for free vars (size (m+k) x (2k+m+1))?
    Even cleaner: m = 5, k <= 28 -> tableau has at most 33 rows and 62 cols, solved in < 0.2 ms!
    Returns (status, obj, x_full, y_dual_m) where status in {'optimal', 'infeasible'}.
    """
    m = len(A)
    n = len(c)
    free = [j for j in range(n) if lb[j] < ub[j]]
    fixed_c = sum(c[j] * lb[j] for j in range(n) if lb[j] == ub[j])
    rhs = [float(b[i] - sum(A[i][j] * lb[j] for j in range(n) if lb[j] == ub[j])) for i in range(m)]

    # Quick single-row Farkas check (exact!)
    for i in range(m):
        min_free = sum(A[i][j] for j in free if A[i][j] < 0)
        if rhs[i] < min_free - 1e-12:
            y = [0.0] * m
            y[i] = 1.0
            return "infeasible", float("-inf"), None, y

    k = len(free)
    if k == 0:
        x_full = [float(lb[j]) for j in range(n)]
        return "optimal", float(fixed_c), x_full, [0.0] * m

    # Build standard LP:
    # Variables: x_0..x_{k-1} (free vars in [0, 1]), s_0..s_{m-1} (resource slacks >= 0),
    #            u_0..u_{k-1} (upper-bound slacks x_p + u_p = 1, u_p >= 0).
    # Total vars = 2k + m; total constraints = m + k.
    # For any row i with rhs[i] < 0, we need Phase I (artificial var).
    # Note: since all A_{i,j} >= 0 in our knapsack/dispatch MIP, if rhs[i] < 0 it was ALREADY caught above!
    # Handle general signs cleanly just in case:
    num_rows = m + k
    neg_rows = [i for i in range(m) if rhs[i] < -1e-12]
    num_art = len(neg_rows)
    num_vars = k + m + k + num_art  # x(0..k-1), s(k..k+m-1), u(k+m..2k+m-1), a(2k+m..num_vars-1)

    # Tableau: rows 0..num_rows-1, last col = RHS
    T = [[0.0] * (num_vars + 1) for _ in range(num_rows + 1)]
    basis = [0] * num_rows
    art_map = {}

    for i in range(m):
        if rhs[i] >= -1e-12:
            for p, j in enumerate(free):
                T[i][p] = float(A[i][j])
            T[i][k + i] = 1.0
            T[i][-1] = max(0.0, rhs[i])
            basis[i] = k + i
        else:
            # Flip sign: -sum A_{i,j} x_j - s_i + a_idx = -rhs[i] > 0
            idx = len(art_map)
            art_col = 2 * k + m + idx
            art_map[i] = art_col
            for p, j in enumerate(free):
                T[i][p] = float(-A[i][j])
            T[i][k + i] = -1.0
            T[i][art_col] = 1.0
            T[i][-1] = -rhs[i]
            basis[i] = art_col

    for p in range(k):
        row_idx = m + p
        T[row_idx][p] = 1.0
        T[row_idx][k + m + p] = 1.0
        T[row_idx][-1] = 1.0
        basis[row_idx] = k + m + p

    def pivot(pr: int, pc: int):
        pv = T[pr][pc]
        inv_pv = 1.0 / pv
        row_pr = T[pr]
        for col in range(num_vars + 1):
            row_pr[col] *= inv_pv
        for r in range(num_rows + 1):
            if r != pr:
                factor = T[r][pc]
                if abs(factor) > 1e-15:
                    row_r = T[r]
                    for col in range(num_vars + 1):
                        row_r[col] -= factor * row_pr[col]
        basis[pr] = pc

    def run_simplex(max_col: int):
        for _ in range(5000):
            # Bland's rule / most negative reduced cost in objective row (maximizing: row[-1] holds -c_bar)
            obj_row = T[num_rows]
            pc = -1
            best = -1e-9
            for col in range(max_col):
                if obj_row[col] < best:
                    best = obj_row[col]
                    pc = col
            if pc == -1:
                return True
            pr = -1
            best_ratio = float("inf")
            for r in range(num_rows):
                a_rc = T[r][pc]
                if a_rc > 1e-10:
                    ratio = T[r][-1] / a_rc
                    if ratio < best_ratio - 1e-12 or (abs(ratio - best_ratio) <= 1e-12 and basis[r] < basis[pr]):
                        best_ratio = ratio
                        pr = r
            if pr == -1:
                return False
            pivot(pr, pc)
        return False

    # Phase I if needed
    if num_art > 0:
        for col in range(num_vars + 1):
            T[num_rows][col] = 0.0
        for i, art_col in art_map.items():
            T[num_rows][art_col] = 1.0
        # Eliminate basic artificial vars from obj row
        for i in art_map:
            for col in range(num_vars + 1):
                T[num_rows][col] -= T[i][col]
        run_simplex(num_vars)
        if T[num_rows][-1] < -1e-7:
            # Infeasible! Dual multipliers are in T[num_rows][k..k+m-1] (sign adjusted)
            y = [max(0.0, T[num_rows][k + i]) for i in range(m)]
            return "infeasible", float("-inf"), None, y
        # Pivot out any zero artificials if present
        for r in range(num_rows):
            if basis[r] >= 2 * k + m:
                for col in range(2 * k + m):
                    if abs(T[r][col]) > 1e-9:
                        pivot(r, col)
                        break

    # Phase II: maximize sum_{p} c_{free[p]} x_p
    for col in range(num_vars + 1):
        T[num_rows][col] = 0.0
    for p, j in enumerate(free):
        T[num_rows][p] = float(-c[j])
    # Eliminate basic variables from Phase II objective row
    for r in range(num_rows):
        bc = basis[r]
        if bc < k:
            coeff = T[num_rows][bc]
            if abs(coeff) > 1e-15:
                for col in range(num_vars + 1):
                    T[num_rows][col] -= coeff * T[r][col]

    run_simplex(2 * k + m)
    obj = fixed_c + T[num_rows][-1]
    x_full = [float(lb[j]) for j in range(n)]
    for r in range(num_rows):
        bc = basis[r]
        if bc < k:
            x_full[free[bc]] = T[r][-1]
    # Dual variables for resource constraints A x <= b are directly T[num_rows][k + i]!
    y_dual = [max(0.0, T[num_rows][k + i]) for i in range(m)]
    return "optimal", obj, x_full, y_dual


def try_extract_dual_cert(
    A: List[List[int]], b: List[int], c: List[int], z_star: int, y_float: List[float], lb: List[int], ub: List[int]
) -> Optional[Tuple[int, List[int]]]:
    for D in [1, 10, 100, 1000, 10000, 100000, 1000000]:
        y_int = [max(0, int(round(yi * D))) for yi in y_float]
        if check_dual_bound_exact(A, b, c, z_star, D, y_int, lb, ub):
            return D, y_int
    return None


def try_extract_farkas_cert(
    A: List[List[int]], b: List[int], y_float: List[float], lb: List[int], ub: List[int]
) -> Optional[List[int]]:
    # Check unit vectors first (smallest possible Farkas proof!)
    m = len(A)
    for i in range(m):
        y = [0] * m
        y[i] = 1
        if check_farkas_exact(A, b, y, lb, ub):
            return y
    for scale in [1, 10, 100, 1000, 10000, 100000]:
        y_int = [max(0, int(round(yi * scale))) for yi in y_float]
        if check_farkas_exact(A, b, y_int, lb, ub):
            return y_int
    return None


def solve_mip_with_cert(A: List[List[int]], b: List[int], c: List[int]):
    n = len(c)
    m = len(A)
    # Pass 1: find true optimal primal x_star via standard BnB
    best_z = -10**18
    best_x = [0] * n

    def is_feas(x: List[int]) -> bool:
        return all(dot_int(A[i], x) <= b[i] for i in range(m))

    # Greedy primal heuristic for strong initial incumbent
    order = sorted(range(n), key=lambda j: c[j] / max(1, sum(A[i][j] for i in range(m))), reverse=True)
    x_init = [0] * n
    for j in order:
        x_init[j] = 1
        if not is_feas(x_init):
            x_init[j] = 0
    best_x = x_init
    best_z = dot_int(c, best_x)

    def bnb_find_opt(lb: List[int], ub: List[int]):
        nonlocal best_z, best_x
        status, obj, x_lp, _ = solve_lp_node(A, b, c, lb, ub)
        if status == "infeasible":
            return
        if obj < best_z + 1.0 - 1e-7:
            return
        # Check integrality
        frac_idx = -1
        best_frac = 0.0
        for j in range(n):
            if lb[j] < ub[j]:
                f = min(x_lp[j], 1.0 - x_lp[j])
                if f > best_frac + 1e-9:
                    best_frac = f
                    frac_idx = j
        if frac_idx == -1 or best_frac < 1e-7:
            x_int = [int(round(v)) for v in x_lp]
            if is_feas(x_int):
                z = dot_int(c, x_int)
                if z > best_z:
                    best_z = z
                    best_x = x_int
            return
        # Branch: try 1 first if x_lp >= 0.5 else 0 first
        lb1, ub1 = list(lb), list(ub)
        lb1[frac_idx] = 1
        lb0, ub0 = list(lb), list(ub)
        ub0[frac_idx] = 0
        if x_lp[frac_idx] >= 0.5:
            bnb_find_opt(lb1, ub1)
            bnb_find_opt(lb0, ub0)
        else:
            bnb_find_opt(lb0, ub0)
            bnb_find_opt(lb1, ub1)

    bnb_find_opt([0] * n, [1] * n)

    # Pass 2: build the minimal exact Lean MIPTree certifying optimality of best_z!
    stats = {"farkas": 0, "dual": 0, "branches": 0}

    def build_cert(lb: List[int], ub: List[int]):
        status, obj, x_lp, y_dual = solve_lp_node(A, b, c, lb, ub)
        if status == "infeasible":
            yf = try_extract_farkas_cert(A, b, y_dual, lb, ub)
            if yf is not None:
                stats["farkas"] += 1
                return ("infeasible", yf)
        else:
            # Try exact dual bound first
            cert = try_extract_dual_cert(A, b, c, best_z, y_dual, lb, ub)
            if cert is not None:
                stats["dual"] += 1
                return ("dualBound", cert[0], cert[1])
            # Also try zero dual vector (pure box bound when all vars fixed!)
            if check_dual_bound_exact(A, b, c, best_z, 1, [0] * m, lb, ub):
                stats["dual"] += 1
                return ("dualBound", 1, [0] * m)

        # Must branch on a free variable
        free = [j for j in range(n) if lb[j] < ub[j]]
        if not free:
            # All fixed: either infeasible or <= best_z!
            for i in range(m):
                y = [0] * m
                y[i] = 1
                if check_farkas_exact(A, b, y, lb, ub):
                    stats["farkas"] += 1
                    return ("infeasible", y)
            assert check_dual_bound_exact(A, b, c, best_z, 1, [0] * m, lb, ub)
            stats["dual"] += 1
            return ("dualBound", 1, [0] * m)

        if x_lp is not None:
            branch_var = max(free, key=lambda j: min(x_lp[j], 1.0 - x_lp[j]))
        else:
            branch_var = free[0]

        stats["branches"] += 1
        lb0, ub0 = list(lb), list(ub)
        ub0[branch_var] = 0
        lb1, ub1 = list(lb), list(ub)
        lb1[branch_var] = 1
        left = build_cert(lb0, ub0)
        right = build_cert(lb1, ub1)
        return ("branch", branch_var, left, right)

    tree = build_cert([0] * n, [1] * n)
    return best_x, best_z, tree, stats


def tree_to_lean(node) -> str:
    kind = node[0]
    if kind == "infeasible":
        ys = ", ".join(str(v) for v in node[1])
        return f"(.infeasible [{ys}])"
    elif kind == "dualBound":
        D, y = node[1], node[2]
        ys = ", ".join(str(v) for v in y)
        return f"(.dualBound {D} [{ys}])"
    else:
        _, var, l, r = node
        return f"(.branch {var} {tree_to_lean(l)} {tree_to_lean(r)})"


def main():
    # Generate a realistic, non-trivial 28-variable, 5-constraint Clean-Energy Grid Dispatch
    # / Multidimensional 0-1 Knapsack MIP with a genuine integrality gap and nontrivial BnB tree
    # exercising BOTH LP-dual and Farkas infeasibility pruning!
    rng = random.Random(2026)
    n = 28
    m = 5
    # 5 resource constraints: Capital ($M), Peak Thermal (MW), CO2 (kt), Transmission (MW), Ramp Reserve
    A = [[rng.randint(8, 45) for _ in range(n)] for _ in range(m)]
    ratios = [0.44, 0.46, 0.32, 0.45, 0.43]
    b = [int(sum(row) * r) for row, r in zip(A, ratios)]
    # Correlated profits (classic hard multidimensional knapsack: profit ~ weighted resource + small noise!)
    c = [
        int(round(0.9 * sum(A[i][j] for i in range(m)) / m + rng.randint(12, 30)))
        for j in range(n)
    ]

    t0 = time.perf_counter()
    root_status, root_lp, _, _ = solve_lp_node(A, b, c, [0] * n, [1] * n)
    x_star, z_star, tree, stats = solve_mip_with_cert(A, b, c)
    dt = (time.perf_counter() - t0) * 1000
    total_leaves = stats["farkas"] + stats["dual"]

    print(f"Benchmark 4: 0-1 Clean-Energy Dispatch MIP (n={n} vars, m={m} constraints, 2^{n}={1<<n:,} assignments)")
    print(f"  Root LP relaxation = {root_lp:.4f}, Exact Integer Optimum z* = {z_star} (integrality gap = {root_lp - z_star:.4f})")
    print(f"  Optimal x* = {x_star} ({sum(x_star)} selected projects)")
    print(f"  BnB Certificate: {stats['branches']} branches, {total_leaves} leaves ({stats['dual']} LP-dual + {stats['farkas']} Farkas)")
    print(f"  Python solve + exact certificate extraction time: {dt:.2f} ms")

    out_path = os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
        "DyadCert",
        "MIPCertData.lean",
    )
    rows_str = ",\n  ".join("[" + ", ".join(str(v) for v in row) + "]" for row in A)
    lines = [
        "module",
        "",
        "public import DyadCert.MIPCertCore",
        "",
        "/-!",
        "# Benchmark 4 Instance & Exact Branch-and-Bound Dual Certificate",
        "",
        f"Auto-generated by `scripts/synth_mip.py`:",
        f"- {n}-variable, {m}-constraint 0-1 Clean-Energy Grid Dispatch / Multidimensional Knapsack MIP.",
        f"- Root LP bound = {root_lp:.4f}, exact integer global optimum z* = {z_star}.",
        f"- BnB certificate: {stats['branches']} internal branches, {total_leaves} leaves "
        f"({stats['dual']} LP-dual + {stats['farkas']} Farkas), synthesized in {dt:.2f} ms.",
        "-/",
        "",
        "@[expose] public section",
        "",
        "namespace DyadCert.MIPCert",
        "",
        "def dispatchA : List (List Int) := [",
        f"  {rows_str}",
        "]",
        "",
        f"def dispatchB : List Int := [{', '.join(str(v) for v in b)}]",
        f"def dispatchC : List Int := [{', '.join(str(v) for v in c)}]",
        f"def dispatchXStar : List Int := [{', '.join(str(v) for v in x_star)}]",
        f"def dispatchZStar : Int := {z_star}",
        "",
        f"def dispatchTree : MIPTree := {tree_to_lean(tree)}",
        "",
        "end DyadCert.MIPCert",
        "",
    ]
    with open(out_path, "w") as f:
        f.write("\n".join(lines))
    print(f"Wrote {out_path} ({len(lines)} lines)")


if __name__ == "__main__":
    main()
