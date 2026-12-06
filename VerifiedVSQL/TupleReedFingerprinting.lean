import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

open Finset BigOperators
namespace VerifiedVSQL.TupleReedFingerprinting

variable {R : Type*} [CommRing R]

/-- Polynomial fingerprint of a `c`-column row at the public point `γ`.
Column `j` is scaled by `γ ^ j`, the Reed-Solomon compression used to check
SQL tuple equality with a few field evaluations. -/
def tupleCompress (c : ℕ) (γ : R) (row : Fin c → R) : R :=
  ∑ j : Fin c, (γ ^ j.val) * row j

/-- Pointwise sum of rows passes inside the fingerprint. -/
theorem tupleCompress_add (c : ℕ) (γ : R) (r1 r2 : Fin c → R) :
    tupleCompress c γ (fun j => r1 j + r2 j) =
      tupleCompress c γ r1 + tupleCompress c γ r2 := by
  unfold tupleCompress
  have hpt :
      ∀ j : Fin c,
        (γ ^ j.val) * (r1 j + r2 j) =
          (γ ^ j.val) * r1 j + (γ ^ j.val) * r2 j := by
    intro j
    ring
  simp_rw [hpt]
  exact sum_add_distrib

/-- Row subtraction passes inside the fingerprint (an update is new minus old). -/
theorem tupleCompress_sub (c : ℕ) (γ : R) (r1 r2 : Fin c → R) :
    tupleCompress c γ (fun j => r1 j - r2 j) =
      tupleCompress c γ r1 - tupleCompress c γ r2 := by
  have hfun : (fun j => r1 j - r2 j) = fun j => r1 j + -r2 j := by
    funext j
    ring
  rw [hfun, tupleCompress_add]
  have hneg : tupleCompress c γ (fun j => -r2 j) = -tupleCompress c γ r2 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← tupleCompress_add]
    have hz : (fun j : Fin c => -r2 j + r2 j) = fun _ => (0 : R) := by
      funext j
      ring
    rw [hz]
    unfold tupleCompress
    simp
  rw [hneg]
  ring

/-- Two-column row as a function on `Fin 2` (column 0, then column 1). -/
def row2 (a0 a1 : R) : Fin 2 → R :=
  fun j => if j = 0 then a0 else a1

/-- Closed form of the fingerprint on a two-column row: `a0 + γ * a1`. -/
theorem tupleCompress_row2 (γ a0 a1 : R) :
    tupleCompress 2 γ (row2 a0 a1) = a0 + γ * a1 := by
  unfold tupleCompress row2
  have hU : (univ : Finset (Fin 2)) = insert (0 : Fin 2) {1} := by
    decide
  rw [hU, sum_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))), sum_singleton]
  simp [pow_zero, pow_one]

/-- If two evaluation points agree on a pair of 2-column rows and `γ1 - γ2`
has a right inverse, the rows are identical. -/
theorem two_col_distinct_rows_separate
    (a0 a1 b0 b1 γ1 γ2 inv : R)
    (h1 : a0 + γ1 * a1 = b0 + γ1 * b1)
    (h2 : a0 + γ2 * a1 = b0 + γ2 * b1)
    (hinv : (γ1 - γ2) * inv = 1) :
    a0 = b0 ∧ a1 = b1 := by
  have hΔ : (γ1 - γ2) * (a1 - b1) = 0 := by
    have hL : (a0 + γ1 * a1) - (a0 + γ2 * a1) = (γ1 - γ2) * a1 := by ring
    have hR : (b0 + γ1 * b1) - (b0 + γ2 * b1) = (γ1 - γ2) * b1 := by ring
    have hE : (γ1 - γ2) * a1 = (γ1 - γ2) * b1 := by
      calc
        (γ1 - γ2) * a1 = (a0 + γ1 * a1) - (a0 + γ2 * a1) := hL.symm
        _ = (b0 + γ1 * b1) - (b0 + γ2 * b1) := by rw [h1, h2]
        _ = (γ1 - γ2) * b1 := hR
    have hsub : (γ1 - γ2) * a1 - (γ1 - γ2) * b1 = 0 := by rw [hE, sub_self]
    have hfac : (γ1 - γ2) * a1 - (γ1 - γ2) * b1 = (γ1 - γ2) * (a1 - b1) := by
      ring
    rw [hfac] at hsub
    exact hsub
  have ha1 : a1 = b1 := by
    have hmul : inv * ((γ1 - γ2) * (a1 - b1)) = 0 := by rw [hΔ, mul_zero]
    have hre : inv * ((γ1 - γ2) * (a1 - b1)) = a1 - b1 := by
      calc
        inv * ((γ1 - γ2) * (a1 - b1)) = ((γ1 - γ2) * inv) * (a1 - b1) := by ring
        _ = (1 : R) * (a1 - b1) := by rw [hinv]
        _ = a1 - b1 := by ring
    rw [hre] at hmul
    exact sub_eq_zero.mp hmul
  have ha0 : a0 = b0 := by
    rw [ha1] at h1
    have hstep : a0 - b0 = (a0 + γ1 * b1) - (b0 + γ1 * b1) := by ring
    have hzero : a0 - b0 = 0 := by rw [hstep, h1, sub_self]
    exact sub_eq_zero.mp hzero
  exact ⟨ha0, ha1⟩

/-- Column subset selected by a coefficient mask (`0` drops a column, `1` keeps it). -/
def applyMask (c : ℕ) (mask row : Fin c → R) : Fin c → R :=
  fun j => mask j * row j

/-- Projecting onto a column subset commutes linearly with row subtraction:
mask-then-subtract and subtract-then-mask have the same fingerprint. -/
theorem projection_subset_cols_hom (c : ℕ) (γ : R) (mask : Fin c → R)
    (r1 r2 : Fin c → R) :
    tupleCompress c γ (applyMask c mask (fun j => r1 j - r2 j)) =
      tupleCompress c γ (applyMask c mask r1) -
        tupleCompress c γ (applyMask c mask r2) := by
  unfold applyMask
  have hpt :
      (fun j => mask j * (r1 j - r2 j)) =
        fun j => mask j * r1 j - mask j * r2 j := by
    funext j
    ring
  rw [hpt]
  exact tupleCompress_sub c γ (fun j => mask j * r1 j) (fun j => mask j * r2 j)

end VerifiedVSQL.TupleReedFingerprinting
