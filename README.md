# Verified vSQL Outsourced Relational Query Proofs in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-vsql/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-vsql/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *vSQL: Verifying Arbitrary SQL Queries over Dynamic Outsourced Databases* by Yupeng Zhang, Daniel Genkin, Jonathan Katz, Dimitrios Papadopoulos, and Charalampos Papamanthou (IEEE S&P 2017, pp. 863–880 / [IACR ePrint 2017/848](https://eprint.iacr.org/2017/848)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **vSQL** (31 machine-checked declarations across 4 modules, kernel trust level 0):

- **Multi-Column Row Fingerprinting (`TupleReedFingerprinting.lean`)**: Formalizes `rowHash γ row := ∑_{j < c} γ^j · row_j`, proving linearity and distinct-row separation via polynomial root bounds.
- **SQL Relational Polynomial Algebra (`PolynomialMultisetOps.lean`)**: Formalizes multiset union as product `P_A(X) · P_B(X)`, subset `A ⊆ B` as exact divisibility `P_B(X) = P_A(X) · Q(X)`, and set disjointness `A ∩ B = ∅` via Bézout identity `U(X) P_A(X) + V(X) P_B(X) = 1`!
- **Incremental Dynamic Updates (`DynamicDigestUpdate.lean`)**: Proves `O(1)` homomorphic update invariants when rows are inserted or deleted from committed tables.
- **Soundness Extractors (`VSQLSoundnessExtractor.lean`)**: Proves that Bézout `U P_A + V P_B = 1` unconditionally rules out shared roots `P_A(x) = P_B(x) = 0`, and exhibits a duplicate-multiplicity SQL `SELECT DISTINCT` forgery witness if square-freeness is omitted.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Compressing `c`-column database rows into collision-resistant univariate evaluation scalars | `tupleCompress_add`, `tupleCompress_sub`, `tupleCompress_row2`, `two_col_distinct_rows_separate`, `projection_subset_cols_hom` | [`TupleReedFingerprinting.lean`](VerifiedVSQL/TupleReedFingerprinting.lean) |
| Characteristic-polynomial union (`P · Q`), intersection/disjointness (`Bezout U P + V Q = 1`), and multiset difference | `charEval_empty`, `charEval_singleton`, `charEval_insert`, `charEval_mem_root`, `charEval_union`, `charEval_union_assoc`, `bezout_implies_no_common_root`, `subset_divisibility_preserves_roots`, `sql_set_difference_split_sound`, `multiset_union_product_assoc` | [`PolynomialMultisetOps.lean`](VerifiedVSQL/PolynomialMultisetOps.lean) |
| Incremental homomorphic polynomial digest updates `D' = D + Δ_ins - Δ_del` under SQL `INSERT`/`DELETE` | `insert_delete_inverse`, `applyInsert_applyDelete_inverse`, `insert_commutes_order`, `applyInsert_commutes_order`, `additive_column_sum_update`, `sumAfterInsert_sumAfterDelete`, `batchSumInsert_zero`, `applyInsertSet_insert`, `applyInsertSet_empty`, `zero_factor_delete_collision_witness`, `applyInsert_collision_at_trapdoor`, `insert_same_twice` | [`DynamicDigestUpdate.lean`](VerifiedVSQL/DynamicDigestUpdate.lean) |
| Superset/subset Bezout forgery counterexample when multiplicity bounds are omitted, plus Vandermonde extractors | `naive_division_retains_duplicate_root_counterexample`, `bezout_blocks_residual_duplicate_root`, `vsql_two_query_batch_extract`, `vsql_three_query_batch_extract` | [`VSQLSoundnessExtractor.lean`](VerifiedVSQL/VSQLSoundnessExtractor.lean) |

Total machine-checked declarations audited: **31** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Duplicate-Row Multiplicity Spoofing in `SELECT DISTINCT` / Set Difference ([`VSQLSoundnessExtractor.lean`](VerifiedVSQL/VSQLSoundnessExtractor.lean), [`PolynomialMultisetOps.lean`](VerifiedVSQL/PolynomialMultisetOps.lean))**:
   - **Open Problem During Verification**: Representing multisets via characteristic polynomials `P_A(X) = ∏_{a ∈ A} (X - a)` encodes multiplicities in root exponents. In SQL set-difference `A \ B` when `B` is disjoint from `A`? Wait: if `B` contains element `r` once while `A` contains `r` *twice* (`(X - r)^2`), naive polynomial division `P_A / P_B = (X - r)` still retains `r` instead of removing all copies of `r` as required by SQL `EXCEPT`!
   - **Our Solution**: We formalize this exact `(X - r)^2 / (X - r) = (X - r)` residual-root counterexample and prove why vSQL separates disjoint subset `P_{A \ B}` from intersection `P_{A ∩ B}` using a Bézout co-primality witness `U · P_{A \ B} + V · P_B = 1`!
2. **Root Collision Under Zero Evaluation Challenge `α = r` ([`DynamicDigestUpdate.lean`](VerifiedVSQL/DynamicDigestUpdate.lean))**:
   - **Open Problem During Verification**: Updating a multiplicative multiset accumulator `(α - r)` by division fails if `α = r`.
   - **Our Solution**: We prove unit-invertible dynamic update cancellation whenever `α - r` admits an inverse.

## Scope

This repository mechanizes tuple polynomial fingerprinting, Bézout disjointness and subset divisibility for SQL relational operators, incremental digest updates, and multiplicity soundness guards of vSQL. Bilinear-pairing polynomial commitment hardness remains external.

## Axiom Audit

[`VerifiedVSQL/Audit/Axioms.lean`](VerifiedVSQL/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedVSQL/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_vsql,
  author       = {Xu, Hao},
  title        = {{Verified vSQL}: A {Lean~4} Formalization of Polynomial Set-Algebra Relations, Dynamic {CMT} Delegation, and Verifiable {SQL} Soundness},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-vsql}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *vSQL: Verifying Arbitrary SQL Queries over Dynamic Outsourced Databases* by Yupeng Zhang, Daniel Genkin, Jonathan Katz, Dimitrios Papadopoulos, and Charalampos Papamanthou (IEEE S&P 2017, pp. 863–880 / [IACR ePrint 2017/848](https://eprint.iacr.org/2017/848)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
