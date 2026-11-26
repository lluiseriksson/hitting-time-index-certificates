"""Unit, AST zero-float, and adversarial forgery tests for HT-INDEX-CERT-1.0."""

from __future__ import annotations

import ast
import copy
import json
from pathlib import Path

import pytest

from src.ht_index_verifier import SCHEMA, verify_certificate, verify_file

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
VERIFIER_PATH = ROOT / "src" / "ht_index_verifier.py"


def _load(cid: str) -> dict:
    return json.loads((CERT_DIR / f"{cid}.json").read_text(encoding="utf-8"))


@pytest.mark.parametrize("cid", [f"C{i:02d}" for i in range(1, 17)])
def test_canonical_certificate_passes(cid: str) -> None:
    res = verify_file(CERT_DIR / f"{cid}.json")
    assert res["file"] == f"{cid}.json"


def test_verifier_is_ast_zero_float() -> None:
    tree = ast.parse(VERIFIER_PATH.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            pytest.fail(f"float literal found: {node.value}")
        if isinstance(node, ast.Name) and node.id == "float":
            pytest.fail("float builtin referenced")
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name not in {"math", "numpy", "scipy", "decimal"}
        if isinstance(node, ast.ImportFrom):
            assert node.module not in {"math", "numpy", "scipy", "decimal"}


def test_reject_wrong_schema() -> None:
    c = _load("C01")
    c["schema"] = "WRONG-1.0"
    with pytest.raises(ValueError, match="schema"):
        verify_certificate(c)


def test_reject_unknown_mode() -> None:
    c = _load("C01")
    c["mode"] = "bogus_mode"
    with pytest.raises(ValueError, match="unknown mode"):
        verify_certificate(c)


def test_reject_non_reduced_fraction() -> None:
    c = _load("C04")
    c["claimed_prop4_lb"] = [524, 6]  # unreduced 262/3
    with pytest.raises(ValueError, match="lowest terms"):
        verify_certificate(c)


def test_reject_float_in_fraction() -> None:
    c = _load("C01")
    c["claimed_ht"] = [75.0, 1]
    with pytest.raises(ValueError, match="exact ints"):
        verify_certificate(c)


def test_reject_bool_as_int() -> None:
    c = _load("C10")
    c["quarter_k"] = True
    with pytest.raises(ValueError, match="exact int"):
        verify_certificate(c)


def test_reject_forged_ht_mode1() -> None:
    c = _load("C01")
    c["claimed_ht"] = [74, 1]
    with pytest.raises(ValueError, match="HT mismatch"):
        verify_certificate(c)


def test_reject_forged_kirchhoff_mode1() -> None:
    c = _load("C02")
    c["claimed_kirchhoff"] = [34, 1]
    with pytest.raises(ValueError, match="Kirchhoff"):
        verify_certificate(c)


def test_reject_forged_prop3_lb() -> None:
    c = _load("C04")
    c["claimed_prop3_lb"] = [83, 1]
    with pytest.raises(ValueError, match="Proposition 3"):
        verify_certificate(c)


def test_reject_forged_prop4_lb() -> None:
    c = _load("C04")
    c["claimed_prop4_lb"] = [263, 3]
    with pytest.raises(ValueError, match="Proposition 4"):
        verify_certificate(c)


def test_reject_forged_p6_disproof_flag() -> None:
    c = _load("C05")
    c["lollipop_exceeds_path"] = False
    with pytest.raises(ValueError, match="flag mismatch"):
        verify_certificate(c)


def test_reject_forged_lollipop_ht() -> None:
    c = _load("C09")
    c["claimed_ht_lollipop"] = [7594, 3]
    with pytest.raises(ValueError, match="HT\\(L\\("):
        verify_certificate(c)


def test_reject_forged_quintic_formula() -> None:
    c = _load("C11")
    c["claimed_EbTc"] += 1
    with pytest.raises(ValueError, match="quintic formulas mismatch"):
        verify_certificate(c)


def test_reject_invalid_quarter_k() -> None:
    c = _load("C10")
    c["quarter_k"] = 0
    with pytest.raises(ValueError, match="quarter_k"):
        verify_certificate(c)


def test_reject_prop8_regime_swap_above() -> None:
    c = _load("C15")
    c["regime"] = "above_threshold_cubic"
    with pytest.raises(ValueError, match="above_threshold_cubic"):
        verify_certificate(c)


def test_reject_prop8_regime_swap_below() -> None:
    c = _load("C14")
    c["regime"] = "below_threshold_quartic"
    with pytest.raises(ValueError, match="below_threshold_quartic"):
        verify_certificate(c)


def test_reject_disconnected_explicit_graph() -> None:
    c = copy.deepcopy(_load("C01"))
    c["graph"] = {"kind": "explicit", "n": 4, "edges": [[0, 1], [2, 3]]}
    with pytest.raises(ValueError, match="not connected"):
        verify_certificate(c)


def test_reject_duplicate_edge_explicit_graph() -> None:
    c = copy.deepcopy(_load("C01"))
    c["graph"] = {"kind": "explicit", "n": 3, "edges": [[0, 1], [1, 0], [1, 2]]}
    with pytest.raises(ValueError, match="duplicate edge"):
        verify_certificate(c)


def test_reject_sparse_path_in_prop8_below_threshold() -> None:
    c = copy.deepcopy(_load("C15"))
    c["graph"] = {"kind": "path", "n": 10}
    c["claimed_kirchhoff"] = [165, 1]
    c["claimed_ht"] = [1885, 1]
    with pytest.raises(ValueError, match="sharp delta"):
        verify_certificate(c)


def test_reject_forged_mode4_ht() -> None:
    c = _load("C14")
    c["claimed_ht"] = [424, 1]
    with pytest.raises(ValueError, match="Prop 8 graph values mismatch"):
        verify_certificate(c)


def test_reject_forged_mode2_path_ht() -> None:
    c = _load("C05")
    c["claimed_ht_path"] = [222, 1]
    with pytest.raises(ValueError, match="HT\\(P_"):
        verify_certificate(c)


def test_reject_nonpositive_denominator() -> None:
    c = _load("C01")
    c["claimed_ht"] = [75, 0]
    with pytest.raises(ValueError, match="q > 0"):
        verify_certificate(c)


def test_reject_self_loop_explicit_graph() -> None:
    c = copy.deepcopy(_load("C01"))
    c["graph"] = {"kind": "explicit", "n": 3, "edges": [[0, 0], [0, 1], [1, 2]]}
    with pytest.raises(ValueError, match="invalid edge endpoints"):
        verify_certificate(c)
