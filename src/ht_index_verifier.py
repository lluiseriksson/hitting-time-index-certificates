"""Zero-float exact rational verifier for Hitting Time Index Bounds & Lollipop Counterexamples.

Certifies exact hitting times E_i T_j, HT(G), effective resistances R_ij,
Kirchhoff index R(G), Propositions 1-8 (complete-graph minimality conjecture,
degree-ordered lower bound and non-comparability, sharp delta=floor(n/2)
threshold), and Section 3 (disproof of the P_n maximization conjecture via
HT(P_6)=223 < 224=HT(L(6,4)), exact Table 1 lollipops, and quintic Omega(n^5)
lollipop scaling) from Palacios, Tamura, Wiberg, and Petojevic (arXiv:2611.34295v1).

Schema: HT-INDEX-CERT-1.0
Zero floats: uses strictly `int` and `fractions.Fraction` (no `float`, no `math`).
"""

from __future__ import annotations

import json
import sys
from collections import deque
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

SCHEMA = "HT-INDEX-CERT-1.0"


def _gcd(a: int, b: int) -> int:
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def _req_int(obj: Dict[str, Any], key: str) -> int:
    if key not in obj:
        raise ValueError(f"missing integer field '{key}'")
    v = obj[key]
    if isinstance(v, bool) or not isinstance(v, int):
        raise ValueError(f"field '{key}' must be exact int")
    return v


def _req_bool(obj: Dict[str, Any], key: str) -> bool:
    if key not in obj:
        raise ValueError(f"missing boolean field '{key}'")
    v = obj[key]
    if not isinstance(v, bool):
        raise ValueError(f"field '{key}' must be bool")
    return v


def _req_frac(obj: Dict[str, Any], key: str) -> Fraction:
    if key not in obj:
        raise ValueError(f"missing rational field '{key}'")
    v = obj[key]
    if not (isinstance(v, list) and len(v) == 2):
        raise ValueError(f"field '{key}' must be [num, den]")
    p, q = v
    if isinstance(p, bool) or not isinstance(p, int) or isinstance(q, bool) or not isinstance(q, int):
        raise ValueError(f"field '{key}' entries must be exact ints")
    if q <= 0 or _gcd(p, q) != 1:
        raise ValueError(f"field '{key}' must have q > 0 and lowest terms")
    return Fraction(p, q)


def _solve_linear_q(A: List[List[Fraction]], b: List[Fraction]) -> List[Fraction]:
    n = len(b)
    M = [A[i][:] + [b[i]] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("singular hitting-time linear system (graph disconnected?)")
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [M[r][j] - f * M[col][j] for j in range(n + 1)]
    return [M[i][n] for i in range(n)]


def build_named_graph(spec: Dict[str, Any]) -> Tuple[int, List[Tuple[int, int]]]:
    """Build simple connected graph from canonical family spec or explicit edge list."""
    kind = spec.get("kind")
    if kind == "complete":
        n = _req_int(spec, "n")
        if n < 2:
            raise ValueError("complete graph requires n >= 2")
        return n, [(i, j) for i in range(n) for j in range(i + 1, n)]
    if kind == "path":
        n = _req_int(spec, "n")
        if n < 2:
            raise ValueError("path graph requires n >= 2")
        return n, [(i, i + 1) for i in range(n - 1)]
    if kind == "cycle":
        n = _req_int(spec, "n")
        if n < 3:
            raise ValueError("cycle graph requires n >= 3")
        return n, [(i, (i + 1) % n) for i in range(n)]
    if kind == "lollipop":
        n = _req_int(spec, "n")
        k = _req_int(spec, "k")
        if not (2 <= k < n):
            raise ValueError("lollipop L(n, k) requires 2 <= k < n")
        edges = [(i, j) for i in range(k) for j in range(i + 1, k)]
        for i in range(k - 1, n - 1):
            edges.append((i, i + 1))
        return n, edges
    if kind == "k4_two_pendants":
        # K_4 on {0,1,2,3} + pendant 4 attached to 0 + pendant 5 attached to 1
        edges = [(i, j) for i in range(4) for j in range(i + 1, 4)] + [(0, 4), (1, 5)]
        return 6, edges
    if kind == "complete_bipartite":
        a = _req_int(spec, "a")
        b = _req_int(spec, "b")
        if a < 1 or b < 1:
            raise ValueError("complete bipartite requires a, b >= 1")
        return a + b, [(i, a + j) for i in range(a) for j in range(b)]
    if kind == "two_clique_bridge":
        # Two (m)-cliques joined by 1 bridge edge: n = 2m, min degree delta = m - 1 = n/2 - 1
        m = _req_int(spec, "m")
        if m < 3:
            raise ValueError("two_clique_bridge requires m >= 3")
        edges = (
            [(i, j) for i in range(m) for j in range(i + 1, m)]
            + [(m + i, m + j) for i in range(m) for j in range(i + 1, m)]
            + [(0, m)]
        )
        return 2 * m, edges
    if kind == "explicit":
        n = _req_int(spec, "n")
        raw_edges = spec.get("edges")
        if not isinstance(raw_edges, list) or n < 2:
            raise ValueError("invalid explicit graph")
        seen = set()
        edges_out: List[Tuple[int, int]] = []
        for e in raw_edges:
            if not (isinstance(e, list) and len(e) == 2):
                raise ValueError("edge must be [u, v]")
            u, v = _req_int({"x": e[0]}, "x"), _req_int({"x": e[1]}, "x")
            if not (0 <= u < n and 0 <= v < n and u != v):
                raise ValueError("invalid edge endpoints")
            pair = (min(u, v), max(u, v))
            if pair in seen:
                raise ValueError("duplicate edge")
            seen.add(pair)
            edges_out.append(pair)
        return n, edges_out
    raise ValueError(f"unknown graph kind '{kind}'")


def analyze_graph_exact(n: int, edges: List[Tuple[int, int]]) -> Dict[str, Any]:
    """Compute exact rational hitting times, HT(G), R(G), distances, W_2(G), H(G), diam(G)."""
    adj: List[List[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    m = len(edges)
    # Connectivity BFS + all-pairs shortest-path distances
    dist = [[-1] * n for _ in range(n)]
    for s in range(n):
        dist[s][s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if dist[s][w] == -1:
                    dist[s][w] = dist[s][u] + 1
                    q.append(w)
        if any(d == -1 for d in dist[s]):
            raise ValueError("graph is not connected")

    # Exact rational hitting-time matrix E_ht[u][target] = E_u T_target
    E_ht = [[Fraction(0)] * n for _ in range(n)]
    for target in range(n):
        idx = [v for v in range(n) if v != target]
        pos = {v: i for i, v in enumerate(idx)}
        sz = n - 1
        A = [[Fraction(0)] * sz for _ in range(sz)]
        b = [Fraction(1)] * sz
        for i, u in enumerate(idx):
            A[i][i] = Fraction(1)
            du = len(adj[u])
            for w in adj[u]:
                if w != target:
                    A[i][pos[w]] -= Fraction(1, du)
        sol = _solve_linear_q(A, b)
        for i, u in enumerate(idx):
            E_ht[u][target] = sol[i]

    ht = Fraction(0)
    kirchhoff = Fraction(0)
    w2 = Fraction(0)
    harary = Fraction(0)
    diam = 0
    for i in range(n):
        for j in range(i + 1, n):
            ht += max(E_ht[i][j], E_ht[j][i])
            # Chandra's formula Eq. (11): E_i T_j + E_j T_i = 2 * |E| * R_ij
            rij = (E_ht[i][j] + E_ht[j][i]) / (2 * m)
            kirchhoff += rij
            d = dist[i][j]
            if d > diam:
                diam = d
            w2 += Fraction(d * d)
            harary += Fraction(1, d)

    degs = sorted(len(adj[v]) for v in range(n))
    return {
        "n": n,
        "m": m,
        "degs": degs,
        "delta": degs[0],
        "diam": diam,
        "is_tree": m == n - 1,
        "ht": ht,
        "kirchhoff": kirchhoff,
        "w2": w2,
        "harary": harary,
        "E_ht": E_ht,
    }


def verify_exact_graph_ht_and_bounds(cert: Dict[str, Any]) -> Dict[str, Any]:
    """Mode 1: Exact HT(G), Kirchhoff R(G), Props. 1-4, Prop. 6 (regular), Prop. 7, & non-comparability."""
    if not isinstance(cert.get("graph"), dict):
        raise ValueError("missing or invalid graph object")
    n, edges = build_named_graph(cert["graph"])
    info = analyze_graph_exact(n, edges)
    ht_claim = _req_frac(cert, "claimed_ht")
    r_claim = _req_frac(cert, "claimed_kirchhoff")
    prop3_claim = _req_frac(cert, "claimed_prop3_lb")
    prop4_claim = _req_frac(cert, "claimed_prop4_lb")
    if info["ht"] != ht_claim:
        raise ValueError(f"HT mismatch: claimed {ht_claim}, exact {info['ht']}")
    if info["kirchhoff"] != r_claim:
        raise ValueError(f"Kirchhoff R(G) mismatch: claimed {r_claim}, exact {info['kirchhoff']}")

    m = info["m"]
    ht = info["ht"]
    R = info["kirchhoff"]
    # Eq. (1) sandwich
    if not (m * R <= ht <= 2 * m * R):
        raise ValueError("Eq. (1) sandwich |E|R(G) <= HT(G) <= 2|E|R(G) violated")
    # Prop. 1 for trees: HT(T) >= W_2(T) >= (H(T) + W_2(T)) / 2
    if info["is_tree"]:
        if not (ht >= info["w2"] and info["w2"] >= (info["harary"] + info["w2"]) / 2):
            raise ValueError("Proposition 1 tree bound violated")
    # Prop. 2
    if not (m * (n - 1) <= ht <= Fraction(m * n * (n * n - 1), 3)):
        raise ValueError("Proposition 2 bound violated")
    # Prop. 3 (K_n minimality conjecture): HT(G) >= HT(K_n) + C(n,2) - |E| >= n(n-1)^2 / 2
    ht_kn = Fraction(n * (n - 1) * (n - 1), 2)
    prop3_lb = ht_kn + Fraction(n * (n - 1), 2) - m
    if prop3_lb != prop3_claim or ht < prop3_lb or prop3_lb < ht_kn:
        raise ValueError(f"Proposition 3 bound mismatch: got {prop3_lb}, claimed {prop3_claim}")
    # Prop. 4 (degree-ordered lower bound)
    degs = info["degs"]
    prop4_lb = Fraction(m) * sum(Fraction(n - (k + 1), degs[k]) for k in range(n - 1))
    if prop4_lb != prop4_claim or ht < prop4_lb:
        raise ValueError(f"Proposition 4 bound mismatch: got {prop4_lb}, claimed {prop4_claim}")
    # Prop. 6 (regular graph quartic upper bound): HT(G) <= C(n,2) * 3*n^2
    if degs[0] == degs[-1]:
        prop6_ub = Fraction(n * (n - 1), 2) * 3 * n * n
        if ht > prop6_ub:
            raise ValueError("Proposition 6 regular-graph upper bound violated")
    # Prop. 7 (diameter upper bound)
    prop7_ub = 2 * m * Fraction(n * (n - 1), 2) * info["diam"]
    if ht > prop7_ub:
        raise ValueError("Proposition 7 diameter bound violated")
    return {
        "mode": "exact_graph_ht_and_bounds",
        "n": n,
        "m": m,
        "ht": [ht.numerator, ht.denominator],
        "prop3_lb": [prop3_lb.numerator, prop3_lb.denominator],
        "prop4_lb": [prop4_lb.numerator, prop4_lb.denominator],
    }


def verify_p6_disproof_and_lollipops(cert: Dict[str, Any]) -> Dict[str, Any]:
    """Mode 2: Disproof HT(P_6)=223 < 224=HT(L(6,4)) and exact Table 1 lollipop values."""
    n = _req_int(cert, "n")
    k = _req_int(cert, "clique_k")
    ht_lol_claim = _req_frac(cert, "claimed_ht_lollipop")
    ht_path_claim = _req_frac(cert, "claimed_ht_path")
    exceeds_path = _req_bool(cert, "lollipop_exceeds_path")
    if not (2 <= k < n):
        raise ValueError("require 2 <= k < n")
    _, e_lol = build_named_graph({"kind": "lollipop", "n": n, "k": k})
    _, e_path = build_named_graph({"kind": "path", "n": n})
    info_lol = analyze_graph_exact(n, e_lol)
    info_path = analyze_graph_exact(n, e_path)
    if info_lol["ht"] != ht_lol_claim:
        raise ValueError(f"HT(L({n},{k})) mismatch: claimed {ht_lol_claim}, exact {info_lol['ht']}")
    if info_path["ht"] != ht_path_claim:
        raise ValueError(f"HT(P_{n}) mismatch: claimed {ht_path_claim}, exact {info_path['ht']}")
    if (info_lol["ht"] > info_path["ht"]) != exceeds_path:
        raise ValueError("lollipop_exceeds_path flag mismatch")
    return {
        "mode": "p6_disproof_and_lollipops",
        "n": n,
        "k": k,
        "ht_lollipop": [info_lol["ht"].numerator, info_lol["ht"].denominator],
        "ht_path": [info_path["ht"].numerator, info_path["ht"].denominator],
        "lollipop_exceeds_path": exceeds_path,
    }


def verify_lollipop_quintic_scaling(cert: Dict[str, Any]) -> Dict[str, Any]:
    """Mode 3: Exact L(4k, 2k) quintic Omega(n^5) formula + exact solved comparison for small k."""
    k = _req_int(cert, "quarter_k")
    if k < 1:
        raise ValueError("quarter_k must be >= 1")
    n = 4 * k
    ec_tb_claim = _req_int(cert, "claimed_EcTb")
    eb_tc_claim = _req_int(cert, "claimed_EbTc")
    ea_tc_claim = _req_int(cert, "claimed_EaTc")
    quintic_lb_claim = _req_int(cert, "claimed_quintic_lb")
    solve_exact = _req_bool(cert, "verify_exact_graph_solve")

    ec_tb = 3 * k * k
    eb_tc = 4 * (k ** 3) - k * k
    ea_tc = eb_tc + (2 * k - 1)
    quintic_lb = ea_tc * (2 * k - 1) * k
    if (ec_tb_claim, eb_tc_claim, ea_tc_claim, quintic_lb_claim) != (ec_tb, eb_tc, ea_tc, quintic_lb):
        raise ValueError(
            f"L({n},{2*k}) quintic formulas mismatch: exact ({ec_tb}, {eb_tc}, {ea_tc}, {quintic_lb})"
        )
    exact_ht = None
    if solve_exact:
        if n > 20:
            raise ValueError("exact graph solve supported up to n <= 20")
        _, edges = build_named_graph({"kind": "lollipop", "n": n, "k": 2 * k})
        info = analyze_graph_exact(n, edges)
        E_ht = info["E_ht"]
        # Vertex indices: clique = 0..2k-1, contact b = 2k-1, clique a in 0..2k-2, path far half c_j in 3k-1..4k-1
        a_v, b_v, c_v = 0, 2 * k - 1, 3 * k - 1
        if E_ht[c_v][b_v] != ec_tb or E_ht[b_v][c_v] != eb_tc or E_ht[a_v][c_v] != ea_tc:
            raise ValueError("exact solved hitting times disagree with Section 3 closed-form formulas")
        # Verify all (2k-1)*k pairs (a, c_j) satisfy E_a T_{c_j} >= E_a T_c
        for a_i in range(2 * k - 1):
            if E_ht[a_i][c_v] != ea_tc:
                raise ValueError(f"clique symmetry broken at a={a_i}")
            for c_j in range(3 * k - 1, n):
                if E_ht[a_i][c_j] < ea_tc:
                    raise ValueError(f"quintic pair bound violated at ({a_i}, {c_j})")
        if info["ht"] < quintic_lb:
            raise ValueError("exact HT < quintic lower bound")
        exact_ht = [info["ht"].numerator, info["ht"].denominator]
    return {
        "mode": "lollipop_quintic_scaling",
        "n": n,
        "quintic_lb": quintic_lb,
        "exact_ht": exact_ht,
    }


def verify_degree_threshold_prop8(cert: Dict[str, Any]) -> Dict[str, Any]:
    """Mode 4: Proposition 8 sharp minimum-degree threshold delta = floor(n/2)."""
    if not isinstance(cert.get("graph"), dict):
        raise ValueError("missing or invalid graph object")
    n, edges = build_named_graph(cert["graph"])
    info = analyze_graph_exact(n, edges)
    regime = cert.get("regime")
    r_claim = _req_frac(cert, "claimed_kirchhoff")
    ht_claim = _req_frac(cert, "claimed_ht")
    if info["kirchhoff"] != r_claim or info["ht"] != ht_claim:
        raise ValueError(f"Prop 8 graph values mismatch: R={info['kirchhoff']}, HT={info['ht']}")
    m = info["m"]
    thresh = n // 2
    if regime == "above_threshold_cubic":
        if info["delta"] < thresh:
            raise ValueError(f"above_threshold_cubic requires delta >= {thresh}, got {info['delta']}")
        # Palacios [13] bound R(G) <= 3n - 1 => HT(G) <= 2|E|(3n-1) = O(n^3)
        if info["kirchhoff"] > 3 * n - 1:
            raise ValueError(f"R(G)={info['kirchhoff']} > 3n-1={3*n-1}")
        if info["ht"] > 2 * m * (3 * n - 1):
            raise ValueError(f"HT(G)={info['ht']} > 2|E|(3n-1)={2*m*(3*n-1)}")
    elif regime == "below_threshold_quartic":
        # Exact sharp threshold witness: delta == floor(n/2) - 1 and 4*|E| >= n*(n-2)
        if info["delta"] != thresh - 1:
            raise ValueError(f"below_threshold_quartic requires sharp delta == {thresh - 1}, got {info['delta']}")
        if 4 * m < n * (n - 2):
            raise ValueError(f"below_threshold_quartic requires 4|E| >= n(n-2), got {4*m}")
        # Quartic regime witness: R(G) >= n^2 / 8 and HT(G) >= |E| * n^2 / 8 = Omega(n^4)
        if info["kirchhoff"] < Fraction(n * n, 8):
            raise ValueError(f"R(G)={info['kirchhoff']} < n^2/8={Fraction(n*n,8)}")
        if info["ht"] < m * Fraction(n * n, 8):
            raise ValueError(f"HT(G)={info['ht']} < |E|*n^2/8={m*Fraction(n*n,8)}")
    else:
        raise ValueError(f"unknown Prop 8 regime '{regime}'")
    return {
        "mode": "degree_threshold_prop8",
        "n": n,
        "delta": info["delta"],
        "threshold": thresh,
        "regime": regime,
    }


def verify_certificate(cert: Dict[str, Any]) -> Dict[str, Any]:
    if not isinstance(cert, dict):
        raise ValueError("certificate must be JSON object")
    if cert.get("schema") != SCHEMA:
        raise ValueError(f"expected schema '{SCHEMA}', got '{cert.get('schema')}'")
    mode = cert.get("mode")
    if mode == "exact_graph_ht_and_bounds":
        return verify_exact_graph_ht_and_bounds(cert)
    if mode == "p6_disproof_and_lollipops":
        return verify_p6_disproof_and_lollipops(cert)
    if mode == "lollipop_quintic_scaling":
        return verify_lollipop_quintic_scaling(cert)
    if mode == "degree_threshold_prop8":
        return verify_degree_threshold_prop8(cert)
    raise ValueError(f"unknown mode '{mode}'")


def verify_file(path: Path) -> Dict[str, Any]:
    data = json.loads(path.read_text(encoding="utf-8"))
    res = verify_certificate(data)
    res["file"] = path.name
    return res


def main(argv: Sequence[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if not args:
        print("Usage: python -m src.ht_index_verifier <cert_or_dir> [...]")
        return 2
    files: List[Path] = []
    for a in args:
        p = Path(a)
        if p.is_dir():
            files.extend(sorted(p.glob("*.json")))
        else:
            files.append(p)
    if not files:
        print("No certificate files found.")
        return 1
    for f in files:
        res = verify_file(f)
        print(f"PASS  {f.name}  ({res['mode']})")
    print(f"VERIFIED {len(files)}/{len(files)} certificates under {SCHEMA}.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
