"""Generate 16 canonical exact-rational certificates (C01-C16) for HT-INDEX-CERT-1.0."""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from src.ht_index_verifier import (
    SCHEMA,
    analyze_graph_exact,
    build_named_graph,
    verify_certificate,
)


def _frac_pair(f: Fraction) -> List[int]:
    return [f.numerator, f.denominator]


def _make_mode1(cid: str, desc: str, graph_spec: Dict[str, Any]) -> Dict[str, Any]:
    n, edges = build_named_graph(graph_spec)
    info = analyze_graph_exact(n, edges)
    m = info["m"]
    ht_kn = Fraction(n * (n - 1) * (n - 1), 2)
    prop3_lb = ht_kn + Fraction(n * (n - 1), 2) - m
    degs = info["degs"]
    prop4_lb = Fraction(m) * sum(Fraction(n - (k + 1), degs[k]) for k in range(n - 1))
    return {
        "schema": SCHEMA,
        "id": cid,
        "mode": "exact_graph_ht_and_bounds",
        "description": desc,
        "graph": graph_spec,
        "claimed_ht": _frac_pair(info["ht"]),
        "claimed_kirchhoff": _frac_pair(info["kirchhoff"]),
        "claimed_prop3_lb": _frac_pair(prop3_lb),
        "claimed_prop4_lb": _frac_pair(prop4_lb),
    }


def _make_mode2(cid: str, desc: str, n: int, k: int) -> Dict[str, Any]:
    _, e_lol = build_named_graph({"kind": "lollipop", "n": n, "k": k})
    _, e_path = build_named_graph({"kind": "path", "n": n})
    info_lol = analyze_graph_exact(n, e_lol)
    info_path = analyze_graph_exact(n, e_path)
    return {
        "schema": SCHEMA,
        "id": cid,
        "mode": "p6_disproof_and_lollipops",
        "description": desc,
        "n": n,
        "clique_k": k,
        "claimed_ht_lollipop": _frac_pair(info_lol["ht"]),
        "claimed_ht_path": _frac_pair(info_path["ht"]),
        "lollipop_exceeds_path": info_lol["ht"] > info_path["ht"],
    }


def _make_mode3(cid: str, desc: str, quarter_k: int, verify_exact: bool) -> Dict[str, Any]:
    k = quarter_k
    ec_tb = 3 * k * k
    eb_tc = 4 * (k ** 3) - k * k
    ea_tc = eb_tc + (2 * k - 1)
    quintic_lb = ea_tc * (2 * k - 1) * k
    return {
        "schema": SCHEMA,
        "id": cid,
        "mode": "lollipop_quintic_scaling",
        "description": desc,
        "quarter_k": k,
        "claimed_EcTb": ec_tb,
        "claimed_EbTc": eb_tc,
        "claimed_EaTc": ea_tc,
        "claimed_quintic_lb": quintic_lb,
        "verify_exact_graph_solve": verify_exact,
    }


def _make_mode4(cid: str, desc: str, graph_spec: Dict[str, Any], regime: str) -> Dict[str, Any]:
    n, edges = build_named_graph(graph_spec)
    info = analyze_graph_exact(n, edges)
    return {
        "schema": SCHEMA,
        "id": cid,
        "mode": "degree_threshold_prop8",
        "description": desc,
        "graph": graph_spec,
        "regime": regime,
        "claimed_kirchhoff": _frac_pair(info["kirchhoff"]),
        "claimed_ht": _frac_pair(info["ht"]),
    }


def generate_all(out_dir: Path) -> List[Path]:
    out_dir.mkdir(parents=True, exist_ok=True)
    certs: List[Dict[str, Any]] = [
        # Mode 1: Exact HT(G), Kirchhoff R(G), Props. 1-4, Prop. 7, non-comparability
        _make_mode1("C01", "Complete graph K_6 attaining Proposition 3 unique minimum HT(K_6)=75", {"kind": "complete", "n": 6}),
        _make_mode1("C02", "Path tree P_6 verifying Proposition 1 W_2(T) improvement over Harary bound", {"kind": "path", "n": 6}),
        _make_mode1("C03", "Cycle C_8 verifying regular-graph Proposition 4 and Proposition 6 bounds", {"kind": "cycle", "n": 8}),
        _make_mode1("C04", "K_4 with two pendant vertices: Proposition 4 (262/3) strictly beats Proposition 3 (82)", {"kind": "k4_two_pendants"}),
        # Mode 2: Disproof of P_n maximization conjecture + exact Table 1 lollipops
        _make_mode2("C05", "Minimal counterexample n=6: HT(P_6)=223 < 224=HT(L(6,4))", 6, 4),
        _make_mode2("C06", "Table 1 exact lollipop witness n=7: HT(L(7,4))=933/2 vs HT(P_7)", 7, 4),
        _make_mode2("C07", "Table 1 exact lollipop witness n=8: HT(L(8,5))=4354/5 vs HT(P_8)", 8, 5),
        _make_mode2("C08", "Table 1 exact lollipop witness n=9: HT(L(9,5))=7632/5 vs HT(P_9)", 9, 5),
        _make_mode2("C09", "Table 1 exact lollipop witness n=10: HT(L(10,6))=7595/3 vs HT(P_10)", 10, 6),
        # Mode 3: Quintic Omega(n^5) lollipop L(4k, 2k) scaling
        _make_mode3("C10", "Quintic lollipop L(8,4) (k=2) with exact linear-system solve", 2, True),
        _make_mode3("C11", "Quintic lollipop L(12,6) (k=3) with exact linear-system solve", 3, True),
        _make_mode3("C12", "Quintic lollipop L(16,8) (k=4) with exact linear-system solve", 4, True),
        _make_mode3("C13", "Asymptotic quintic lollipop L(40,20) (k=10) closed-form witness", 10, False),
        # Mode 4: Proposition 8 sharp minimum-degree threshold delta = floor(n/2)
        _make_mode4("C14", "Complete bipartite K_{5,5} (n=10, delta=5=n/2): cubic regime R(G)<=3n-1", {"kind": "complete_bipartite", "a": 5, "b": 5}, "above_threshold_cubic"),
        _make_mode4("C15", "Two-clique bridge 2K_5+e (n=10, delta=4=n/2-1): quartic regime R(G)>=n^2/8", {"kind": "two_clique_bridge", "m": 5}, "below_threshold_quartic"),
        _make_mode4("C16", "Two-clique bridge 2K_7+e (n=14, delta=6=n/2-1): quartic regime R(G)>=n^2/8", {"kind": "two_clique_bridge", "m": 7}, "below_threshold_quartic"),
    ]

    written: List[Path] = []
    for cert in certs:
        verify_certificate(cert)
        p = out_dir / f"{cert['id']}.json"
        p.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
        written.append(p)
    return written


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    files = generate_all(root / "certificates")
    print(f"Generated and verified {len(files)} certificates in {root / 'certificates'}.")
