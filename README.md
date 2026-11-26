# Formal Certification of Hitting Time Index Bounds, the Sharp Degree Threshold, and Lollipop Counterexamples (`HT-INDEX-CERT-1.0`)

**Author:** Lluis Eriksson  
**Target Preprint:** José Luis Palacios, Shunya Tamura, Jason Wiberg, and Aleksandar Petojević, *"The hitting time index: bounds, a sharp threshold, the proof of a conjecture and the disproof of another conjecture"* (`arXiv:2611.34295v1`, November 2026)  
**Licenses:** Manuscript & figures `CC-BY-4.0`; Lean 4 kernel, verifier, tests, and certificates `MIT`

## Artifact Overview

This repository provides an independent, machine-checked formal verification and zero-float exact rational certificate suite (`HT-INDEX-CERT-1.0`) auditing the core results of `arXiv:2611.34295v1`:

1. **Constructive Lean 4.35.0 Kernel (`lean/HittingTimeIndexCert.lean`):** 18 theorems (`0 sorry`, `0` custom axioms, `0 Classical.choice`, `0` warnings) certifying Proposition 1–8 algebraic/probabilistic inequalities, the proof of the $K_n$ minimality conjecture, the $K_4$ + two pendants non-comparability witness ($262/3 > 82$), the sharp $\delta = \lfloor n/2 \rfloor$ cubic-to-quartic threshold inequalities, the minimal counterexample $\mathrm{HT}(P_6)=223 < 224=\mathrm{HT}(L(6,4))$, the exact Table 1 rational lollipop witnesses, and the quintic $\Omega(n^5)$ lower bound for $L(4k, 2k)$.
2. **AST-Audited Zero-Float Rational Verifier (`src/ht_index_verifier.py`):** Solves exact rational hitting-time systems over $\mathbb{Q}$ (`fractions.Fraction`, zero floating-point operations) across four verification modes (`exact_graph_ht_and_bounds`, `p6_disproof_and_lollipops`, `lollipop_quintic_scaling`, `degree_threshold_prop8`).
3. **16 Canonical Certificates (`certificates/C01.json`–`C16.json`)** and **39 Unit & Adversarial Forgery Tests (`tests/test_verifier.py`)**.

## Quick Reproduction

```bash
cd lean && lake build && cd ..
python scripts/generate_certificates.py
python -m src.ht_index_verifier certificates/
pytest -q
python scripts/generate_figures.py
```
