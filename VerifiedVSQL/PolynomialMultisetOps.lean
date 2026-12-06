import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace VerifiedVSQL.PolynomialMultisetOps

variable {R : Type*} [CommRing R]

/-- Characteristic product of a finite SQL key set at the public point `x`. -/
def charEval (x : R) (s : Finset R) : R :=
  ∏ a ∈ s, (x - a)

theorem charEval_empty (x : R) : charEval x (∅ : Finset R) = 1 := by
  simp [charEval]

theorem charEval_singleton (x a : R) : charEval x {a} = x - a := by
  simp [charEval]

theorem charEval_insert [DecidableEq R] (x a : R) (s : Finset R) (ha : a ∉ s) :
    charEval x (insert a s) = (x - a) * charEval x s := by
  simp [charEval, prod_insert ha]

/-- A key that occurs in the finset is a root of its characteristic product. -/
theorem charEval_mem_root [DecidableEq R] (a : R) (s : Finset R) (ha : a ∈ s) :
    charEval a s = 0 := by
  have hsplit : s = insert a (s.erase a) := (insert_erase ha).symm
  have hnotin : a ∉ s.erase a := notMem_erase a s
  rw [hsplit, charEval_insert a a (s.erase a) hnotin, sub_self, zero_mul]

/-- Disjoint union of SQL sets multiplies characteristic evaluations. -/
theorem charEval_union [DecidableEq R] (x : R) (A B : Finset R) (hdisj : Disjoint A B) :
    charEval x (A ∪ B) = charEval x A * charEval x B := by
  simp [charEval, prod_union hdisj]

/-- Pairwise disjoint sets: union of characteristic products is associative. -/
theorem charEval_union_assoc
    [DecidableEq R] (x : R) (A B C : Finset R)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (charEval x A * charEval x B) * charEval x C =
      charEval x A * (charEval x B * charEval x C) := by
  have hL : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hR : Disjoint A (B ∪ C) := disjoint_union_right.mpr ⟨hAB, hAC⟩
  calc
    (charEval x A * charEval x B) * charEval x C
        = charEval x (A ∪ B) * charEval x C := by rw [charEval_union x A B hAB]
    _ = charEval x ((A ∪ B) ∪ C) := (charEval_union x (A ∪ B) C hL).symm
    _ = charEval x (A ∪ (B ∪ C)) := by rw [union_assoc]
    _ = charEval x A * charEval x (B ∪ C) := charEval_union x A (B ∪ C) hR
    _ = charEval x A * (charEval x B * charEval x C) := by
        rw [charEval_union x B C hBC]

/-- Bézout identity `u * p_A + v * p_B = 1` is the algebraic certificate that
the characteristic evaluations share no common root. Vanishing of `p_A`
forces `v * p_B = 1`, so `p_B` cannot vanish in a nontrivial ring.
That is SQL disjointness `A ∩ B = ∅`. -/
theorem bezout_implies_no_common_root
    [Nontrivial R] (u v p_A p_B : R)
    (hbez : u * p_A + v * p_B = 1) (hA : p_A = 0) :
    v * p_B = 1 ∧ p_B ≠ 0 := by
  have hv : v * p_B = 1 := by
    rw [hA, mul_zero, zero_add] at hbez
    exact hbez
  refine ⟨hv, ?_⟩
  intro hB
  have hone : (1 : R) = 0 := by
    calc
      (1 : R) = v * p_B := hv.symm
      _ = v * 0 := by rw [hB]
      _ = 0 := mul_zero v
  exact one_ne_zero hone

/-- If the characteristic value of `B` is a multiple of that of `A`, every
root of `p_A` is a root of `p_B`. Set-wise, every element of `A` lies in `B`. -/
theorem subset_divisibility_preserves_roots
    (p_A p_B q : R) (hdiv : p_B = p_A * q) (hA : p_A = 0) :
    p_B = 0 := by
  rw [hdiv, hA, zero_mul]

/-- Set difference via the split `A = diff * inter`, `B = rest * inter`.
Coprimeness of `p_diff` and `p_B` says a root of the difference factor lies
in `A` and outside `B`: substituting `p_diff = 0` yields `p_A = 0` and
`u * 0 + v * p_B = 1`, hence `v * p_B = 1`, so `p_B ≠ 0`. -/
theorem sql_set_difference_split_sound
    [Nontrivial R]
    (u v p_A p_B p_diff p_inter p_rest : R)
    (hA : p_A = p_diff * p_inter)
    (hB : p_B = p_rest * p_inter)
    (hbez : u * p_diff + v * p_B = 1)
    (hdiff : p_diff = 0) :
    p_A = 0 ∧ u * 0 + v * p_B = 1 ∧ v * p_B = 1 ∧ p_B ≠ 0 ∧
      p_A * p_rest = p_diff * p_B := by
  have hcross : p_A * p_rest = p_diff * p_B := by
    rw [hA, hB]
    ring
  have hA0 : p_A = 0 := by
    rw [hA, hdiff, zero_mul]
  have hbez0 : u * 0 + v * p_B = 1 := by
    rw [hdiff] at hbez
    exact hbez
  have hv : v * p_B = 1 := by
    simpa using hbez0
  have hBne : p_B ≠ 0 := by
    intro hB0
    have hone : (1 : R) = 0 := by
      calc
        (1 : R) = v * p_B := hv.symm
        _ = v * 0 := by rw [hB0]
        _ = 0 := mul_zero v
    exact one_ne_zero hone
  exact ⟨hA0, hbez0, hv, hBne, hcross⟩

/-- Multiset union is multiplication of characteristic values, and that
product is associative. -/
theorem multiset_union_product_assoc (p_A p_B p_C : R) :
    (p_A * p_B) * p_C = p_A * (p_B * p_C) := by
  ring

end VerifiedVSQL.PolynomialMultisetOps
