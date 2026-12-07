#!/usr/bin/env python3
"""
Exact bit-identical Python mirror of DyadCert.Core DInt + BoxTree synthesizer
for Benchmark 1 (Nonlinear Damped Pendulum Lyapunov) and Benchmark 2 (4D ACC CBF).
Outputs exact Lean 4 BoxTree definitions and prints benchmark timings.
"""

import math
import os
import time
from dataclasses import dataclass
from typing import Callable, List, Tuple


def fdiv(a: int, b: int) -> int:
    return a // b


def cdiv(a: int, b: int) -> int:
    return -((-a) // b)


@dataclass(frozen=True)
class DInt:
    lo: int
    hi: int
    prec: int

    def rescale(self, p: int) -> "DInt":
        if self.prec == p:
            return self
        elif self.prec < p:
            s = 1 << (p - self.prec)
            return DInt(self.lo * s, self.hi * s, p)
        else:
            s = 1 << (self.prec - p)
            return DInt(fdiv(self.lo, s), cdiv(self.hi, s), p)

    @staticmethod
    def one(p: int) -> "DInt":
        s = 1 << p
        return DInt(s, s, p)

    @staticmethod
    def of_int(k: int, p: int) -> "DInt":
        s = 1 << p
        return DInt(k * s, k * s, p)

    @staticmethod
    def of_dyad(m: int, p: int) -> "DInt":
        return DInt(m, m, p)

    @staticmethod
    def of_rat(num: int, den: int, p: int) -> "DInt":
        s = 1 << p
        return DInt(fdiv(num * s, den), cdiv(num * s, den), p)

    def widen(self, u: int) -> "DInt":
        return DInt(self.lo - u, self.hi + u, self.prec)

    def clamp(self, loB: int, hiB: int) -> "DInt":
        return DInt(max(self.lo, loB), min(self.hi, hiB), self.prec)

    def neg(self) -> "DInt":
        return DInt(-self.hi, -self.lo, self.prec)

    def scale_int(self, k: int) -> "DInt":
        if k >= 0:
            return DInt(k * self.lo, k * self.hi, self.prec)
        else:
            return DInt(k * self.hi, k * self.lo, self.prec)

    def div_nat(self, n: int) -> "DInt":
        return DInt(fdiv(self.lo, n), cdiv(self.hi, n), self.prec)

    def add(self, other: "DInt") -> "DInt":
        if self.prec == other.prec:
            return DInt(self.lo + other.lo, self.hi + other.hi, self.prec)
        p = max(self.prec, other.prec)
        a = self.rescale(p)
        b = other.rescale(p)
        return DInt(a.lo + b.lo, a.hi + b.hi, p)

    def sub(self, other: "DInt") -> "DInt":
        if self.prec == other.prec:
            return DInt(self.lo - other.hi, self.hi - other.lo, self.prec)
        p = max(self.prec, other.prec)
        a = self.rescale(p)
        b = other.rescale(p)
        return DInt(a.lo - b.hi, a.hi - b.lo, p)

    def mul(self, other: "DInt") -> "DInt":
        p1 = self.lo * other.lo
        p2 = self.lo * other.hi
        p3 = self.hi * other.lo
        p4 = self.hi * other.hi
        mn = min(p1, p2, p3, p4)
        mx = max(p1, p2, p3, p4)
        s = 1 << min(self.prec, other.prec)
        return DInt(fdiv(mn, s), cdiv(mx, s), max(self.prec, other.prec))

    def sq(self) -> "DInt":
        s = 1 << self.prec
        a2 = self.lo * self.lo
        b2 = self.hi * self.hi
        mx = max(a2, b2)
        if self.lo <= 0 and 0 <= self.hi:
            return DInt(0, cdiv(mx, s), self.prec)
        else:
            return DInt(fdiv(min(a2, b2), s), cdiv(mx, s), self.prec)

    def sin(self) -> "DInt":
        p = self.prec
        S = 1 << p
        if 4 * S <= self.hi - self.lo:
            return DInt(-S, S, p)
        mid = fdiv(self.lo + self.hi, 2)
        dx = DInt(self.lo - mid, self.hi - mid, p)
        rad = max(mid - self.lo, self.hi - mid)
        err = cdiv(rad * rad, 2 * S)
        sc, cc = d_sin_cos_pt(p, mid)
        return sc.add(cc.mul(dx)).widen(err).clamp(-S, S)


def nat_log2(n: int) -> int:
    return 0 if n <= 1 else n.bit_length() - 1


def trig_order(p: int) -> int:
    if p <= 20:
        return 2
    elif p <= 36:
        return 3
    return p // 8 + 2


def d_cos_poly(u2: DInt, k: int) -> DInt:
    term = DInt.one(u2.prec)
    acc = DInt.one(u2.prec)
    for j in range(k):
        term = term.mul(u2).div_nat((2 * j + 1) * (2 * j + 2)).neg()
        acc = acc.add(term)
    return acc


def d_sin_poly(u: DInt, u2: DInt, k: int) -> DInt:
    term = u
    acc = u
    for j in range(k):
        term = term.mul(u2).div_nat((2 * j + 2) * (2 * j + 3)).neg()
        acc = acc.add(term)
    return acc


def d_sin_cos_small(m: int, u: DInt) -> Tuple[DInt, DInt]:
    u2 = u.sq()
    S = 1 << u.prec
    uSin = cdiv(S, math.factorial(4 * m + 3))
    uCos = cdiv(S, math.factorial(4 * m + 2))
    s = d_sin_poly(u, u2, 2 * m).widen(uSin).clamp(-S, S)
    c = d_cos_poly(u2, 2 * m).widen(uCos).clamp(-S, S)
    return s, c


def d_double_angle(p: int, k: int, s: DInt, c: DInt) -> Tuple[DInt, DInt]:
    S = 1 << p
    for _ in range(k):
        s2 = s.mul(c).scale_int(2).clamp(-S, S)
        c2 = c.sq().scale_int(2).sub(DInt.one(p)).clamp(-S, S)
        s, c = s2, c2
    return s, c


def d_sin_cos_pt(p: int, m: int) -> Tuple[DInt, DInt]:
    a = abs(m)
    k = 0 if a <= (1 << p) else nat_log2(a) + 1 - p
    u = DInt.of_dyad(a, p).div_nat(1 << k)
    s, c = d_double_angle(p, k, *d_sin_cos_small(trig_order(p), u))
    return (s, c) if m >= 0 else (s.neg(), c)


def split_half(box: List[DInt], dim: int) -> Tuple[List[DInt], List[DInt]]:
    I = box[dim]
    if I.lo + 1 < I.hi:
        mid = fdiv(I.lo + I.hi, 2)
        b1, b2 = list(box), list(box)
        b1[dim] = DInt(I.lo, mid, I.prec)
        b2[dim] = DInt(mid, I.hi, I.prec)
        return b1, b2
    else:
        mid = I.lo + I.hi
        b1, b2 = list(box), list(box)
        b1[dim] = DInt(2 * I.lo, mid, I.prec + 1)
        b2[dim] = DInt(mid, 2 * I.hi, I.prec + 1)
        return b1, b2


def synthesize_tree(
    eval_fn: Callable[[List[DInt]], DInt],
    box: List[DInt],
    mode: str,
    dims: List[int],
    max_depth: int = 18,
    depth: int = 0,
):
    val = eval_fn(box)
    ok = (
        (mode == "pos" and val.lo > 0)
        or (mode == "neg" and val.hi < 0)
        or (mode == "nonneg" and val.lo >= 0)
    )
    if ok:
        return ("leaf",), 1
    if depth >= max_depth:
        raise RuntimeError(f"Failed at depth {depth}: box={box}, val={val}")
    best_dim = max(dims, key=lambda d: (box[d].hi - box[d].lo) / (1 << box[d].prec))
    b1, b2 = split_half(box, best_dim)
    t1, n1 = synthesize_tree(eval_fn, b1, mode, dims, max_depth, depth + 1)
    t2, n2 = synthesize_tree(eval_fn, b2, mode, dims, max_depth, depth + 1)
    return ("splitHalf", best_dim, t1, t2), n1 + n2


def tree_to_lean(tree) -> str:
    if tree[0] == "leaf":
        return ".leaf"
    _, dim, t1, t2 = tree
    return f"(.splitHalf {dim} {tree_to_lean(t1)} {tree_to_lean(t2)})"


PREC1 = 16
PREC2 = 16


def eval_pendulum_V(box: List[DInt]) -> DInt:
    # V(x1, x2) = (3/4) x1^2 + (1/2) x1 x2 + (1/2) x2^2
    x1, x2 = box[0], box[1]
    return x1.sq().scale_int(3).div_nat(4).add(x1.mul(x2).div_nat(2)).add(x2.sq().div_nat(2))


def eval_pendulum_Vdot(box: List[DInt]) -> DInt:
    # Exact algebraic form of grad V . f:
    # -(x1/2 + x2) * sin(x1) - x1^2/4 + (1/2) * x1 * x2 - x2^2/2
    x1, x2 = box[0], box[1]
    t1 = x1.div_nat(2).add(x2).mul(x1.sin()).neg()
    t2 = x1.sq().div_nat(4).neg()
    t3 = x1.mul(x2).div_nat(2)
    t4 = x2.sq().div_nat(2).neg()
    return t1.add(t2).add(t3).add(t4)


def eval_acc_Lf_h(box: List[DInt]) -> DInt:
    # box = [d, ve, vl, theta]
    _, ve, vl, theta = box[0], box[1], box[2], box[3]
    u = DInt.of_int(-5, PREC2)
    drag = DInt.of_rat(1, 10, PREC2).add(ve.div_nat(200)).add(ve.sq().div_nat(2000))
    grade = theta.sin().scale_int(10)
    f_d = vl.sub(ve)
    f_ve = u.sub(drag).add(grade)
    dh_dve = DInt.of_rat(-3, 2, PREC2).sub(ve.div_nat(4))
    return f_d.add(dh_dve.mul(f_ve))


def main():
    S1 = 1 << PREC1
    R = 3 * S1
    eps = S1 // 16
    strips = [
        ("Right", [DInt(eps, R, PREC1), DInt(-R, R, PREC1)]),
        ("Left", [DInt(-R, -eps, PREC1), DInt(-R, R, PREC1)]),
        ("Top", [DInt(-eps, eps, PREC1), DInt(eps, R, PREC1)]),
        ("Bot", [DInt(-eps, eps, PREC1), DInt(-R, -eps, PREC1)]),
    ]
    t0 = time.perf_counter()
    v_trees = {}
    vd_trees = {}
    v_leaves = 0
    vd_leaves = 0
    for name, box in strips:
        tv, nv = synthesize_tree(eval_pendulum_V, box, "pos", [0, 1], max_depth=18)
        tvd, nvd = synthesize_tree(eval_pendulum_Vdot, box, "neg", [0, 1], max_depth=18)
        v_trees[name] = (tv, nv)
        vd_trees[name] = (tvd, nvd)
        v_leaves += nv
        vd_leaves += nvd
    dt1 = (time.perf_counter() - t0) * 1000

    S2 = 1 << PREC2
    th_bound = cdiv(S2, 10)  # 6554 / 65536 >= 1/10
    acc_box = [
        DInt(0, 200 * S2, PREC2),
        DInt(0, 35 * S2, PREC2),
        DInt(0, 35 * S2, PREC2),
        DInt(-th_bound, th_bound, PREC2),
    ]
    t1 = time.perf_counter()
    acc_tree, acc_leaves = synthesize_tree(eval_acc_Lf_h, acc_box, "pos", [1, 3], max_depth=16)
    dt2 = (time.perf_counter() - t1) * 1000

    out_path = os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
        "DyadCert",
        "NonlinearControlCerts.lean",
    )
    lines = [
        "module",
        "",
        "public import DyadCert.Core",
        "",
        "/-!",
        "# Adaptive Dyadic Certificate Trees for Benchmarks 1 and 2",
        "",
        f"Auto-generated by `scripts/synth_control.py` (Benchmark 1 synth: {dt1:.1f} ms, "
        f"V leaves: {v_leaves}, Vdot leaves: {vd_leaves}; Benchmark 2 synth: {dt2:.1f} ms, "
        f"ACC CBF leaves: {acc_leaves}).",
        "-/",
        "",
        "@[expose] public section",
        "",
        "namespace DyadCert.NonlinearControl",
        "",
    ]
    for name, _ in strips:
        tv, _ = v_trees[name]
        lines.append(f"def pendVTree{name} : BoxTree := {tree_to_lean(tv)}")
        lines.append("")
    for name, _ in strips:
        tvd, _ = vd_trees[name]
        lines.append(f"def pendVdotTree{name} : BoxTree := {tree_to_lean(tvd)}")
        lines.append("")
    lines.append(f"def accCbfTree : BoxTree := {tree_to_lean(acc_tree)}")
    lines.append("")
    lines.append("end DyadCert.NonlinearControl")
    lines.append("")

    with open(out_path, "w") as f:
        f.write("\n".join(lines))

    print(f"Benchmark 1: R=[-3,3]^2 \\ (-1/16,1/16)^2 | V leaves={v_leaves}, Vdot leaves={vd_leaves} | synth={dt1:.2f} ms")
    print(f"Benchmark 2: 4D ACC [0,200]x[0,35]x[0,35]x[-1/10,1/10] | leaves={acc_leaves} | synth={dt2:.2f} ms")
    print(f"Wrote {out_path} ({len(lines)} lines)")


if __name__ == "__main__":
    main()
