import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace VerifiedVSQL.DynamicDigestUpdate

variable {R : Type*} [CommRing R]

/-- Linear factor attached to an encoded SQL tuple `r` at trapdoor `α`. -/
def insertFactor (α r : R) : R :=
  α - r

/-- `INSERT` multiplies the polynomial digest by `(α - r)`. -/
def applyInsert (D α r : R) : R :=
  D * insertFactor α r

/-- `DELETE` multiplies by a precomputed inverse of the inserted factor. -/
def applyDelete (D inv : R) : R :=
  D * inv

/-- Running SQL `SUM` after one inserted column value. -/
def sumAfterInsert (S v : R) : R :=
  S + v

/-- Running SQL `SUM` after one deleted column value. -/
def sumAfterDelete (S v : R) : R :=
  S - v

/-- Batch of `k` inserted column values added to a SQL `SUM`. -/
def batchSumInsert (S : R) {k : ℕ} (v : Fin k → R) : R :=
  S + ∑ i : Fin k, v i

/-- Digest of a whole inserted key set: `D` times the characteristic product. -/
def applyInsertSet (D α : R) (rows : Finset R) : R :=
  D * ∏ r ∈ rows, insertFactor α r

/-- Inserting tuple `r` and deleting it restores the digest in one multiplication. -/
theorem insert_delete_inverse (D α r inv : R) (hinv : (α - r) * inv = 1) :
    (D * (α - r)) * inv = D := by
  calc
    (D * (α - r)) * inv = D * ((α - r) * inv) := mul_assoc D (α - r) inv
    _ = D * 1 := by rw [hinv]
    _ = D := mul_one D

/-- The same cancellation, stated on the `INSERT` / `DELETE` operations. -/
theorem applyInsert_applyDelete_inverse (D α r inv : R) (hinv : insertFactor α r * inv = 1) :
    applyDelete (applyInsert D α r) inv = D := by
  unfold applyDelete applyInsert insertFactor
  exact insert_delete_inverse D α r inv hinv

/-- Two inserts commute, so the digest is independent of SQL insertion order. -/
theorem insert_commutes_order (D α r1 r2 : R) :
    (D * (α - r1)) * (α - r2) = (D * (α - r2)) * (α - r1) := by
  ring

theorem applyInsert_commutes_order (D α r1 r2 : R) :
    applyInsert (applyInsert D α r1) α r2 = applyInsert (applyInsert D α r2) α r1 := by
  unfold applyInsert insertFactor
  exact insert_commutes_order D α r1 r2

/-- One column value can be removed from the `SUM`, and `k` inserts add `∑ v i`. -/
theorem additive_column_sum_update (S v : R) {k : ℕ} (vals : Fin k → R) :
    (S + v) - v = S ∧ batchSumInsert S vals = S + ∑ i : Fin k, vals i := by
  refine ⟨?_, rfl⟩
  abel

theorem sumAfterInsert_sumAfterDelete (S v : R) :
    sumAfterDelete (sumAfterInsert S v) v = S := by
  unfold sumAfterDelete sumAfterInsert
  exact (additive_column_sum_update S v (fun _ : Fin 0 => 0)).1

/-- An empty insert batch leaves the column `SUM` unchanged. -/
theorem batchSumInsert_zero (S : R) (v : Fin 0 → R) : batchSumInsert S v = S := by
  have h := (additive_column_sum_update S (0 : R) v).2
  simpa using h

/-- Inserting one key extends the characteristic product of a key set. -/
theorem applyInsertSet_insert [DecidableEq R] (D α a : R) (s : Finset R) (ha : a ∉ s) :
    applyInsertSet D α (insert a s) = applyInsert (applyInsertSet D α s) α a := by
  simp only [applyInsertSet, applyInsert, prod_insert ha]
  ring

theorem applyInsertSet_empty (D α : R) : applyInsertSet D α (∅ : Finset R) = D := by
  simp [applyInsertSet]

/-- At trapdoor `α = r` the delete factor is zero, so distinct digests collide. -/
theorem zero_factor_delete_collision_witness
    (D1 D2 α r : ℤ) (htrap : α = r) (hdistinct : D1 ≠ D2) :
    (α - r) = 0 ∧ D1 * (α - r) = D2 * (α - r) ∧ D1 ≠ D2 := by
  refine ⟨?_, ?_, hdistinct⟩
  · rw [htrap, sub_self]
  · rw [htrap, sub_self, mul_zero, mul_zero]

/-- The same collision, read on the `INSERT` operation over `ℤ`. -/
theorem applyInsert_collision_at_trapdoor
    (D1 D2 α r : ℤ) (htrap : α = r) (hdistinct : D1 ≠ D2) :
    applyInsert D1 α r = applyInsert D2 α r ∧ D1 ≠ D2 := by
  have h := zero_factor_delete_collision_witness D1 D2 α r htrap hdistinct
  refine ⟨?_, h.2.2⟩
  unfold applyInsert insertFactor
  exact h.2.1

/-- A second insert of the same tuple squares the linear factor. -/
theorem insert_same_twice (D α r : R) :
    applyInsert (applyInsert D α r) α r = D * insertFactor α r ^ 2 := by
  unfold applyInsert insertFactor
  ring

end VerifiedVSQL.DynamicDigestUpdate
