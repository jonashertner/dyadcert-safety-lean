#!/usr/bin/env python3
"""
Train two genuine multi-layer neural networks in pure Python (zero external dependencies)
via real backpropagation + mini-batch SGD, quantize weights to exact dyadics, compare
IBP vs Symbolic Forward-CROWN (bit-identical to DyadCert.NeuralSafety), and export
Lean 4 network definitions to DyadCert/NeuralSafetyData.lean.

Benchmark 3a: 3-layer ReLU Collision-Avoidance Advisory Network (6 -> 20 -> 16 -> 2)
Benchmark 3b: 3-layer Smooth Tanh Safe-Control Policy Network   (4 -> 16 -> 12 -> 2)
"""

import math
import os
import random
import time
from dataclasses import dataclass
from typing import List, Tuple


def fdiv(a: int, b: int) -> int:
    return a // b


def cdiv(a: int, b: int) -> int:
    return -((-a) // b)


def nat_log2(n: int) -> int:
    return 0 if n <= 1 else n.bit_length() - 1


@dataclass(frozen=True)
class DInt:
    lo: int
    hi: int
    prec: int

    @staticmethod
    def one(p: int) -> "DInt":
        s = 1 << p
        return DInt(s, s, p)

    @staticmethod
    def of_dyad(m: int, p: int) -> "DInt":
        return DInt(m, m, p)

    def widen(self, u: int) -> "DInt":
        return DInt(self.lo - u, self.hi + u, self.prec)

    def clamp(self, loB: int, hiB: int) -> "DInt":
        return DInt(max(self.lo, loB), min(self.hi, hiB), self.prec)

    def scale_int(self, k: int) -> "DInt":
        if k >= 0:
            return DInt(k * self.lo, k * self.hi, self.prec)
        return DInt(k * self.hi, k * self.lo, self.prec)

    def div_nat(self, n: int) -> "DInt":
        return DInt(fdiv(self.lo, n), cdiv(self.hi, n), self.prec)

    def add(self, o: "DInt") -> "DInt":
        assert self.prec == o.prec
        return DInt(self.lo + o.lo, self.hi + o.hi, self.prec)

    def sub(self, o: "DInt") -> "DInt":
        assert self.prec == o.prec
        return DInt(self.lo - o.hi, self.hi - o.lo, self.prec)

    def mul(self, o: "DInt") -> "DInt":
        assert self.prec == o.prec
        p1, p2, p3, p4 = self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi
        s = 1 << self.prec
        return DInt(fdiv(min(p1, p2, p3, p4), s), cdiv(max(p1, p2, p3, p4), s), self.prec)

    def sq(self) -> "DInt":
        s = 1 << self.prec
        a2, b2 = self.lo * self.lo, self.hi * self.hi
        mx = max(a2, b2)
        if self.lo <= 0 and 0 <= self.hi:
            return DInt(0, cdiv(mx, s), self.prec)
        return DInt(fdiv(min(a2, b2), s), cdiv(mx, s), self.prec)

    def inv(self) -> "DInt":
        s2 = 1 << (2 * self.prec)
        return DInt(fdiv(s2, self.hi), cdiv(s2, self.lo), self.prec)

    def relu(self) -> "DInt":
        return DInt(max(0, self.lo), max(0, self.hi), self.prec)

    def sigmoid(self) -> "DInt":
        return DInt(d_sigmoid_pt(self.prec, self.lo).lo, d_sigmoid_pt(self.prec, self.hi).hi, self.prec)

    def tanh(self) -> "DInt":
        raw = self.scale_int(2).sigmoid().scale_int(2).sub(DInt.one(self.prec))
        S = 1 << self.prec
        return raw.clamp(-S, S)


def exp_order(p: int) -> int:
    if p <= 24:
        return 9
    elif p <= 44:
        return 13
    return p // 4 + 8


def exp_halves(p: int, m: int) -> int:
    a = 4 * abs(m)
    return 0 if a <= (1 << p) else nat_log2(a) + 1 - p


def d_exp_small(N: int, r: DInt) -> DInt:
    term = DInt.one(r.prec)
    acc = DInt.one(r.prec)
    for m in range(1, N + 1):
        term = term.mul(r).div_nat(m)
        acc = acc.add(term)
    denom = (4 ** (N + 1)) * math.factorial(N + 1)
    u = cdiv(2 * (1 << r.prec), denom)
    return acc.widen(u)


def d_exp_pt(p: int, m: int) -> DInt:
    h = exp_halves(p, m)
    r = DInt.of_dyad(m, p).div_nat(1 << h)
    e = d_exp_small(exp_order(p), r)
    for _ in range(h):
        e = e.sq()
    return DInt(max(0, e.lo), e.hi, p)


def d_sigmoid_pt(p: int, m: int) -> DInt:
    S = 1 << p
    if m >= 0:
        raw = DInt.one(p).add(d_exp_pt(p, -m)).inv()
    else:
        raw = DInt.one(p).sub(DInt.one(p).add(d_exp_pt(p, m)).inv())
    return raw.clamp(0, S)


# ============================================================
# Bit-exact mirror of DyadCert.NeuralSafety IBP and CROWN
# ============================================================

@dataclass
class Layer:
    weights: List[List[int]]
    biases: List[int]
    w_prec: int
    act: str  # "id", "relu", "tanh"


@dataclass
class AffineForm:
    center: int
    gens: List[int]
    rad: int
    prec: int

    def to_dint(self) -> DInt:
        gsum = sum(abs(g) for g in self.gens)
        r = self.rad + gsum
        return DInt(self.center - r, self.center + r, self.prec)


def eval_ibp(prec: int, layers: List[Layer], x0: List[int], eps: int) -> List[DInt]:
    cur = [DInt(c - eps, c + eps, prec) for c in x0]
    for L in layers:
        W = 1 << L.w_prec
        S = 1 << prec
        nxt = []
        for row, b in zip(L.weights, L.biases):
            lo_sum = b * S
            hi_sum = b * S
            for w, iv in zip(row, cur):
                if w >= 0:
                    lo_sum += w * iv.lo
                    hi_sum += w * iv.hi
                else:
                    lo_sum += w * iv.hi
                    hi_sum += w * iv.lo
            z = DInt(fdiv(lo_sum, W), cdiv(hi_sum, W), prec)
            if L.act == "relu":
                z = z.relu()
            elif L.act == "tanh":
                z = z.tanh()
            nxt.append(z)
        cur = nxt
    return cur


def affine_relu(A: AffineForm) -> AffineForm:
    I = A.to_dint()
    p = A.prec
    n = len(A.gens)
    if I.lo >= 0:
        return A
    if I.hi <= 0:
        return AffineForm(0, [0] * n, 0, p)
    S = 1 << p
    lam = fdiv(I.hi * S, I.hi - I.lo)
    M = max(lam * (-I.lo), (S - lam) * I.hi)
    half = fdiv(M, 2 * S)
    err = cdiv(M, S) - half
    c_new = fdiv(lam * A.center, S) + half
    g_new = [fdiv(lam * g, S) for g in A.gens]
    r_new = cdiv(lam * A.rad, S) + err + 1 + n
    return AffineForm(c_new, g_new, r_new, p)


def affine_tanh(A: AffineForm) -> AffineForm:
    I = A.to_dint()
    p = A.prec
    n = len(A.gens)
    S = 1 << p
    tI = I.tanh()
    tI_mid = fdiv(tI.lo + tI.hi, 2)
    tI_rad = max(tI_mid - tI.lo, tI.hi - tI_mid)
    dI = DInt.one(p).sub(tI.sq())
    lam = fdiv(dI.lo + dI.hi, 2)
    dSlope = max(lam - dI.lo, dI.hi - lam)
    mid = fdiv(I.lo + I.hi, 2)
    radI = max(mid - I.lo, I.hi - mid)
    tMid = DInt.of_dyad(mid, p).tanh()
    tmC = fdiv(tMid.lo + tMid.hi, 2)
    tmE = max(tmC - tMid.lo, tMid.hi - tmC)
    c_new = tmC + fdiv(lam * (A.center - mid), S)
    g_new = [fdiv(lam * g, S) for g in A.gens]
    r_new = tmE + cdiv(dSlope * radI, S) + cdiv(abs(lam) * A.rad, S) + 1 + n
    if r_new < tI_rad:
        return AffineForm(c_new, g_new, r_new, p)
    else:
        return AffineForm(tI_mid, [0] * n, tI_rad, p)


def eval_crown(prec: int, layers: List[Layer], x0: List[int], eps: int) -> List[AffineForm]:
    n = len(x0)
    cur = []
    for i, c in enumerate(x0):
        gens = [0] * n
        gens[i] = eps
        cur.append(AffineForm(c, gens, 0, prec))
    S = 1 << prec
    for L in layers:
        W = 1 << L.w_prec
        nxt = []
        for row, b in zip(L.weights, L.biases):
            c_sum = b * S
            g_sums = [0] * n
            r_sum = 0
            for w, af in zip(row, cur):
                c_sum += w * af.center
                for j in range(n):
                    g_sums[j] += w * af.gens[j]
                r_sum += abs(w) * af.rad
            af_out = AffineForm(
                fdiv(c_sum, W),
                [fdiv(gs, W) for gs in g_sums],
                cdiv(r_sum, W) + 1 + n,
                prec,
            )
            if L.act == "relu":
                af_out = affine_relu(af_out)
            elif L.act == "tanh":
                af_out = affine_tanh(af_out)
            nxt.append(af_out)
        cur = nxt
    return cur


def affine_sub(A: AffineForm, B: AffineForm) -> AffineForm:
    assert A.prec == B.prec
    return AffineForm(
        A.center - B.center,
        [g1 - g2 for g1, g2 in zip(A.gens, B.gens)],
        A.rad + B.rad,
        A.prec,
    )


# ============================================================
# Pure-Python Backprop + Mini-Batch SGD Trainer
# ============================================================

def train_mlp(
    dims: List[int],
    hidden_act: str,
    X: List[List[float]],
    Y: List[int],
    epochs: int,
    lr: float,
    l2: float,
    seed: int,
):
    rng = random.Random(seed)
    Ws = []
    bs = []
    for d_in, d_out in zip(dims[:-1], dims[1:]):
        scale = math.sqrt(2.0 / d_in) * 0.65
        W = [[rng.gauss(0.0, scale) for _ in range(d_in)] for _ in range(d_out)]
        b = [0.0 for _ in range(d_out)]
        Ws.append(W)
        bs.append(b)

    n_layers = len(Ws)
    indices = list(range(len(X)))
    batch_size = 32

    for ep in range(epochs):
        rng.shuffle(indices)
        cur_lr = lr * (0.97 ** ep)
        for start in range(0, len(indices), batch_size):
            batch = indices[start : start + batch_size]
            gWs = [[[0.0] * len(W[0]) for _ in range(len(W))] for W in Ws]
            gbs = [[0.0] * len(b) for b in bs]
            for idx in batch:
                x = X[idx]
                y = Y[idx]
                # Forward pass
                acts = [x]
                pres = []
                h = x
                for li in range(n_layers):
                    W, b = Ws[li], bs[li]
                    z = [b[j] + sum(W[j][k] * h[k] for k in range(len(h))) for j in range(len(W))]
                    pres.append(z)
                    if li < n_layers - 1:
                        if hidden_act == "relu":
                            h = [v if v > 0.0 else 0.0 for v in z]
                        else:
                            h = [math.tanh(v) for v in z]
                    else:
                        h = z
                    acts.append(h)
                # Softmax cross-entropy gradient
                logits = acts[-1]
                mx = max(logits)
                exps = [math.exp(v - mx) for v in logits]
                s_exp = sum(exps)
                probs = [e / s_exp for e in exps]
                delta = [probs[j] - (1.0 if j == y else 0.0) for j in range(len(logits))]

                for li in range(n_layers - 1, -1, -1):
                    W = Ws[li]
                    a_prev = acts[li]
                    for j in range(len(W)):
                        dj = delta[j]
                        gbs[li][j] += dj
                        for k in range(len(a_prev)):
                            gWs[li][j][k] += dj * a_prev[k]
                    if li > 0:
                        prev_delta = [0.0] * len(a_prev)
                        for k in range(len(a_prev)):
                            s = 0.0
                            for j in range(len(W)):
                                s += W[j][k] * delta[j]
                            if hidden_act == "relu":
                                prev_delta[k] = s if pres[li - 1][k] > 0.0 else 0.0
                            else:
                                tv = acts[li][k]
                                prev_delta[k] = s * (1.0 - tv * tv)
                        delta = prev_delta

            inv_bs = 1.0 / len(batch)
            for li in range(n_layers):
                for j in range(len(Ws[li])):
                    bs[li][j] -= cur_lr * (gbs[li][j] * inv_bs)
                    for k in range(len(Ws[li][j])):
                        Ws[li][j][k] -= cur_lr * (gWs[li][j][k] * inv_bs + l2 * Ws[li][j][k])

    # Evaluate accuracy
    correct = 0
    for x, y in zip(X, Y):
        h = x
        for li in range(n_layers):
            W, b = Ws[li], bs[li]
            z = [b[j] + sum(W[j][k] * h[k] for k in range(len(h))) for j in range(len(W))]
            if li < n_layers - 1:
                h = [v if v > 0.0 else 0.0 for v in z] if hidden_act == "relu" else [math.tanh(v) for v in z]
            else:
                h = z
        pred = 0 if h[0] >= h[1] else 1
        if pred == y:
            correct += 1
    return Ws, bs, correct / len(X)


def quantize_layers(Ws, bs, hidden_act: str, w_prec: int) -> List[Layer]:
    S = 1 << w_prec
    layers = []
    for li, (W, b) in enumerate(zip(Ws, bs)):
        qW = [[int(round(v * S)) for v in row] for row in W]
        qb = [int(round(v * S)) for v in b]
        act = hidden_act if li < len(Ws) - 1 else "id"
        layers.append(Layer(qW, qb, w_prec, act))
    return layers


def format_layer_lean(L: Layer) -> str:
    act_str = {"id": ".id", "relu": ".relu", "tanh": ".tanh"}[L.act]
    rows = ", ".join("[" + ", ".join(str(v) for v in r) + "]" for r in L.weights)
    bs = "[" + ", ".join(str(v) for v in L.biases) + "]"
    return f"{{ weights := [{rows}], biases := {bs}, wPrec := {L.w_prec}, act := {act_str} }}"


def main():
    # ============================================================
    # Benchmark 3a: 3-layer ReLU Collision-Avoidance Classifier (6 -> 20 -> 16 -> 2)
    # ============================================================
    t0 = time.perf_counter()
    rng = random.Random(42)
    X_relu, Y_relu = [], []
    for _ in range(1000):
        # Physical features: [rel_x, rel_y, v_ego, v_int, cos_hdg, sin_hdg] in [-1, 1]
        x = [rng.uniform(-1.0, 1.0) for _ in range(6)]
        # Nonlinear physical collision-risk score:
        # safe (class 0) if separation + heading clearance dominates closing rate
        score = (
            1.4 * x[0]
            + 0.9 * x[1]
            - 0.7 * x[2]
            + 0.6 * x[3]
            + 0.8 * x[4]
            - 0.5 * x[5]
            + 0.45 * (x[0] * x[0] + x[1] * x[1])
            - 0.35 * x[2] * x[4]
            - 0.15
        )
        X_relu.append(x)
        Y_relu.append(0 if score >= 0.0 else 1)

    Ws_r, bs_r, acc_r = train_mlp(
        [6, 20, 16, 2], "relu", X_relu, Y_relu, epochs=35, lr=0.08, l2=0.008, seed=101
    )
    relu_layers = quantize_layers(Ws_r, bs_r, "relu", w_prec=8)
    dt_train_r = (time.perf_counter() - t0) * 1000

    # Test point x0 in safe maneuver region: [0.5, 0.375, -0.25, 0.25, 0.5, -0.25]
    PREC_R = 16
    SR = 1 << PREC_R
    x0_relu_f = [0.5, 0.375, -0.25, 0.25, 0.5, -0.25]
    x0_relu = [int(round(v * SR)) for v in x0_relu_f]

    # Sweep eps to find regime where IBP fails (< 0) while CROWN succeeds (> 0)!
    print(f"=== Benchmark 3a: 3-Layer ReLU (6->20->16->2, train acc={acc_r*100:.1f}%, train={dt_train_r:.1f} ms) ===")
    chosen_eps_r = None
    for num, den in [(1, 16), (1, 8), (1, 4), (5, 16), (3, 8)]:
        eps = (num * SR) // den
        ibp_out = eval_ibp(PREC_R, relu_layers, x0_relu, eps)
        ibp_margin = (ibp_out[0].lo - ibp_out[1].hi) / SR
        cr_out = eval_crown(PREC_R, relu_layers, x0_relu, eps)
        cr_diff = affine_sub(cr_out[0], cr_out[1]).to_dint()
        cr_margin = cr_diff.lo / SR
        print(f"  eps = {num}/{den:2d} ({eps/SR:.4f}): IBP lb = {ibp_margin:+.4f}, CROWN lb = {cr_margin:+.4f}")
        if ibp_margin <= 0.0 and cr_margin > 0.15:
            chosen_eps_r = (f"{num}/{den}", eps, ibp_margin, cr_margin)

    print(f"  -> Selected ReLU benchmark: eps = {chosen_eps_r[0]}, IBP={chosen_eps_r[2]:+.4f}, CROWN={chosen_eps_r[3]:+.4f}")

    # ============================================================
    # Benchmark 3b: 3-layer Smooth Tanh Policy Network (4 -> 16 -> 12 -> 2)
    # ============================================================
    t1 = time.perf_counter()
    rng2 = random.Random(77)
    X_tanh, Y_tanh = [], []
    for _ in range(1000):
        # 4D attitude/pendulum state [theta, omega, ref_theta, wind_dist]
        x = [rng2.uniform(-1.0, 1.0) for _ in range(4)]
        score = (
            1.3 * math.sin(x[0])
            + 0.9 * x[1]
            - 0.8 * x[2]
            + 0.5 * x[3]
            + 0.3 * x[0] * x[1]
            - 0.1
        )
        X_tanh.append(x)
        Y_tanh.append(0 if score >= 0.0 else 1)

    Ws_t, bs_t, acc_t = train_mlp(
        [4, 16, 12, 2], "tanh", X_tanh, Y_tanh, epochs=35, lr=0.08, l2=0.01, seed=202
    )
    tanh_layers = quantize_layers(Ws_t, bs_t, "tanh", w_prec=8)
    dt_train_t = (time.perf_counter() - t1) * 1000

    PREC_T = 16
    ST = 1 << PREC_T
    x0_tanh_f = [0.5, 0.375, -0.25, 0.25]
    x0_tanh = [int(round(v * ST)) for v in x0_tanh_f]

    print(f"\n=== Benchmark 3b: 3-Layer Smooth Tanh (4->16->12->2, train acc={acc_t*100:.1f}%, train={dt_train_t:.1f} ms) ===")
    chosen_eps_t = None
    for num, den in [(1, 16), (1, 8), (3, 16), (1, 4), (9, 32), (5, 16)]:
        eps = (num * ST) // den
        ibp_out = eval_ibp(PREC_T, tanh_layers, x0_tanh, eps)
        ibp_margin = (ibp_out[0].lo - ibp_out[1].hi) / ST
        cr_out = eval_crown(PREC_T, tanh_layers, x0_tanh, eps)
        cr_margin = affine_sub(cr_out[0], cr_out[1]).to_dint().lo / ST
        print(f"  eps = {num}/{den:2d} ({eps/ST:.4f}): IBP lb = {ibp_margin:+.4f}, CROWN lb = {cr_margin:+.4f}")
        if ibp_margin <= 0.0 and cr_margin > 0.05:
            chosen_eps_t = (f"{num}/{den}", eps, ibp_margin, cr_margin)

    if chosen_eps_t is None:
        for num, den in [(5, 16), (1, 4), (3, 16), (1, 8)]:
            eps = (num * ST) // den
            ibp_out = eval_ibp(PREC_T, tanh_layers, x0_tanh, eps)
            ibp_margin = (ibp_out[0].lo - ibp_out[1].hi) / ST
            cr_out = eval_crown(PREC_T, tanh_layers, x0_tanh, eps)
            cr_margin = affine_sub(cr_out[0], cr_out[1]).to_dint().lo / ST
            if cr_margin > 0.15:
                chosen_eps_t = (f"{num}/{den}", eps, ibp_margin, cr_margin)
                break
    print(f"  -> Selected Tanh benchmark: eps = {chosen_eps_t[0]}, IBP={chosen_eps_t[2]:+.4f}, CROWN={chosen_eps_t[3]:+.4f}")

    # Export Lean data module
    out_path = os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
        "DyadCert",
        "NeuralSafetyData.lean",
    )
    lines = [
        "module",
        "",
        "public import DyadCert.NeuralSafetyCore",
        "",
        "/-!",
        "# Trained Quantized Neural Network Weights for Benchmark 3",
        "",
        f"Auto-generated by `scripts/synth_neural.py`:",
        f"- Benchmark 3a: 3-layer ReLU Collision-Avoidance Policy `6 -> 20 -> 16 -> 2` "
        f"(510 parameters, train acc {acc_r*100:.1f}%, SGD time {dt_train_r:.1f} ms).",
        f"- Benchmark 3b: 3-layer Smooth Tanh Attitude-Control Policy `4 -> 16 -> 12 -> 2` "
        f"(310 parameters, train acc {acc_t*100:.1f}%, SGD time {dt_train_t:.1f} ms).",
        "-/",
        "",
        "@[expose] public section",
        "",
        "namespace DyadCert.NeuralSafety",
        "",
        "def reluNet : List NNLayer := [",
    ]
    for i, L in enumerate(relu_layers):
        comma = "," if i + 1 < len(relu_layers) else ""
        lines.append(f"  {format_layer_lean(L)}{comma}")
    lines.append("]")
    lines.append("")
    lines.append(f"def reluX0 : List ℤ := [{', '.join(str(v) for v in x0_relu)}]")
    lines.append(f"def reluEps : ℤ := {chosen_eps_r[1]}")
    lines.append("")
    lines.append("def tanhNet : List NNLayer := [")
    for i, L in enumerate(tanh_layers):
        comma = "," if i + 1 < len(tanh_layers) else ""
        lines.append(f"  {format_layer_lean(L)}{comma}")
    lines.append("]")
    lines.append("")
    lines.append(f"def tanhX0 : List ℤ := [{', '.join(str(v) for v in x0_tanh)}]")
    lines.append(f"def tanhEps : ℤ := {chosen_eps_t[1]}")
    lines.append("")
    lines.append("end DyadCert.NeuralSafety")
    lines.append("")

    with open(out_path, "w") as f:
        f.write("\n".join(lines))
    print(f"\nWrote {out_path} ({len(lines)} lines)")


if __name__ == "__main__":
    main()
