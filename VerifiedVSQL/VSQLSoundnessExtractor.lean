import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
vSQL soundness: duplicate-multiplicity `EXCEPT` and Vandermonde extractors.

Naive division of `P_A = (x - r)^2` by `P_B = x - r` returns a quotient that
still vanishes at `x = r`. A Bézout witness `u * q_diff + v * p_B = 1` blocks
that residual root. Batch checks then extract the zero error vector from two
or three polynomial challenges.
-/

namespace VerifiedVSQL.VSQLSoundnessExtractor

variable {R : Type*} [CommRing R]

/-- Characteristic value of the duplicated key multiset `{r, r}`. -/
def pA_dup (x r : ℤ) : ℤ := (x - r) ^ 2

/-- Characteristic value of the singleton `{r}`. -/
def pB_single (x r : ℤ) : ℤ := x - r

/-- Quotient left by cancelling one factor `(x - r)`. -/
def q_naive (x r : ℤ) : ℤ := x - r

/-- `p_A(x) = p_B(x) * (x - r)`, yet `q(r) = r - r = 0`. Division without
the Bézout relation `U * P_{A\B} + V * P_B = 1` does not certify `EXCEPT`. -/
theorem naive_division_retains_duplicate_root_counterexample (r : ℤ) :
    (∀ x : ℤ, pA_dup x r = pB_single x r * q_naive x r) ∧
      q_naive r r = 0 ∧ (r - r : ℤ) = 0 := by
  refine ⟨fun x => ?_, ?_, ?_⟩
  · unfold pA_dup pB_single q_naive; ring
  · unfold q_naive; ring
  · ring

/-- If `u * q_diff + v * p_B = 1` and `p_B` vanishes, `q_diff` cannot. -/
theorem bezout_blocks_residual_duplicate_root
    [Nontrivial R] (u v q_diff p_B : R)
    (hbez : u * q_diff + v * p_B = 1) (hB : p_B = 0) : q_diff ≠ 0 := by
  intro hq
  have hone : (1 : R) = 0 := by
    calc
      (1 : R) = u * q_diff + v * p_B := hbez.symm
      _ = u * 0 + v * 0 := by rw [hq, hB]
      _ = 0 := by ring
  exact one_ne_zero hone

/-- Left-multiply a vanished gap equation by the modular inverse of the gap. -/
private theorem mul_inv_gap_zero
    (gap inv z : R) (hinv : gap * inv = 1) (hz : gap * z = 0) : z = 0 := by
  calc
    z = 1 * z := by ring
    _ = (gap * inv) * z := by rw [hinv]
    _ = inv * (gap * z) := by ring
    _ = inv * 0 := by rw [hz]
    _ = 0 := by ring

/-- Two challenges: `e0 + β1 e1 = e0 + β2 e1 = 0` and `(β1 - β2) * inv = 1`
force `e0 = e1 = 0`. -/
theorem vsql_two_query_batch_extract
    (e0 e1 β1 β2 inv : R)
    (h1 : e0 + β1 * e1 = 0) (h2 : e0 + β2 * e1 = 0)
    (hinv : (β1 - β2) * inv = 1) : e0 = 0 ∧ e1 = 0 := by
  have hgap : (β1 - β2) * e1 = 0 := by
    have hid : (β1 - β2) * e1 = (e0 + β1 * e1) - (e0 + β2 * e1) := by ring
    rw [hid, h1, h2, sub_self]
  have he1 : e1 = 0 := mul_inv_gap_zero (β1 - β2) inv e1 hinv hgap
  have he0 : e0 = 0 := by rw [he1] at h1; simpa using h1
  exact ⟨he0, he1⟩

/-- Three quadratic challenges. Invertible Vandermonde gaps extract
`e0 = e1 = e2 = 0` over any commutative ring. -/
theorem vsql_three_query_batch_extract
    (e0 e1 e2 β1 β2 β3 inv12 inv13 inv23 : R)
    (h1 : e0 + β1 * e1 + β1 ^ 2 * e2 = 0)
    (h2 : e0 + β2 * e1 + β2 ^ 2 * e2 = 0)
    (h3 : e0 + β3 * e1 + β3 ^ 2 * e2 = 0)
    (h12 : (β1 - β2) * inv12 = 1) (h13 : (β1 - β3) * inv13 = 1)
    (h23 : (β2 - β3) * inv23 = 1) : e0 = 0 ∧ e1 = 0 ∧ e2 = 0 := by
  have row (β δ inv : R) (hb : e0 + β * e1 + β ^ 2 * e2 = 0)
      (hd : e0 + δ * e1 + δ ^ 2 * e2 = 0) (hi : (β - δ) * inv = 1) :
      e1 + (β + δ) * e2 = 0 := by
    have hz : (β - δ) * e1 + (β ^ 2 - δ ^ 2) * e2 = 0 := by
      have hid :
          (β - δ) * e1 + (β ^ 2 - δ ^ 2) * e2 =
            (e0 + β * e1 + β ^ 2 * e2) - (e0 + δ * e1 + δ ^ 2 * e2) := by ring
      rw [hid, hb, hd, sub_self]
    have hred : (β - δ) * (e1 + (β + δ) * e2) = 0 := by
      have hfac :
          (β - δ) * (e1 + (β + δ) * e2) =
            (β - δ) * e1 + (β ^ 2 - δ ^ 2) * e2 := by ring
      rw [hfac, hz]
    exact mul_inv_gap_zero (β - δ) inv (e1 + (β + δ) * e2) hi hred
  have hA : e1 + (β1 + β2) * e2 = 0 := row β1 β2 inv12 h1 h2 h12
  have hB : e1 + (β1 + β3) * e2 = 0 := row β1 β3 inv13 h1 h3 h13
  have hpair : (β2 - β3) * e2 = 0 := by
    have hid :
        (β2 - β3) * e2 = (e1 + (β1 + β2) * e2) - (e1 + (β1 + β3) * e2) := by ring
    rw [hid, hA, hB, sub_self]
  have he2 : e2 = 0 := mul_inv_gap_zero (β2 - β3) inv23 e2 h23 hpair
  have he1 : e1 = 0 := by rw [he2] at hA; simpa using hA
  have he0 : e0 = 0 := by rw [he1, he2] at h1; simpa using h1
  exact ⟨he0, he1, he2⟩

end VerifiedVSQL.VSQLSoundnessExtractor
