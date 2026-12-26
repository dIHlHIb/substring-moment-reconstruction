import Moments.Combine
import Moments.Identity
/-!
# From an ambiguous word to a split of its half vector

If `y ∉ {x, x^R}` has the same moments as `x`, then `h = x - y` and `g = x - y^R`
form a nontrivial split (`Wit`) of the half vector of `x`, with the rows in both orders.
-/

namespace Moments
open Classical

theorem rev_rev {n : Nat} (y : Word n) : rev (rev y) = y := by
  funext i; simp only [rev]; congr 1; apply Fin.ext; simp only; omega

theorem word_ext {n : Nat} {x y : Word n} (h : ∀ j, j < n → bit x j = bit y j) : x = y := by
  funext i
  have := h i.val i.isLt
  unfold bit at this; simp only [i.isLt, dite_true] at this
  revert this; cases x i <;> cases y i <;> simp

theorem sameMoments_rev {n : Nat} (y : Word n) : SameMoments y (rev y) := by
  rw [sameMoments_iff]
  refine ⟨fun j hj => ?_, fun k _ _ => ?_⟩
  · rw [bit_rev y j hj, bit_rev y (n - 1 - j) (by omega), show n - 1 - (n - 1 - j) = j by omega]; omega
  · apply sumTo_eq_zero; intro i _
    have : win (gDiff y (rev y)) i k = 0 := by
      apply sumTo_eq_zero; intro t _
      simp only [gDiff, rev_rev]; omega
    rw [this, Int.mul_zero]

theorem sameMoments_trans {n : Nat} {x y z : Word n} (h1 : SameMoments x y) (h2 : SameMoments y z) :
    SameMoments x z := by
  intro k hk1 hk2
  have a := h1 k hk1 hk2; have b := h2 k hk1 hk2
  exact ⟨a.1.trans b.1, a.2.trans b.2⟩

theorem hDiff_rev {n : Nat} (x y : Word n) : hDiff x (rev y) = gDiff x y := rfl

theorem gDiff_rev {n : Nat} (x y : Word n) : gDiff x (rev y) = hDiff x y := by
  funext j; simp only [gDiff, hDiff, rev_rev]

/-- A nonzero antisymmetric sequence is nonzero in its first half. -/
theorem antisym_half {f : Nat → Int} {n : Nat} (hf : Antisym f n) (j : Nat) (hj : j < n)
    (hne : f j ≠ 0) : ∃ i, i < n / 2 ∧ f i ≠ 0 := by
  by_cases h : j < n / 2
  · exact ⟨j, h, hne⟩
  · have e := hf j hj
    by_cases h' : n - 1 - j < n / 2
    · exact ⟨n - 1 - j, h', by rw [e]; omega⟩
    · have : n - 1 - j = j := by omega
      rw [this] at e; omega

theorem half_getD {n : Nat} (x : Word n) (j : Nat) (hj : j < n / 2) : (half x).getD j 0 = vDiff x j :=
  getD_range_map _ _ j hj

/-- **Reduction.** An ambiguous pair gives a nontrivial split of the half vector. -/
theorem wit_of_ambiguous {n : Nat} {x y : Word n} (hxy : SameMoments x y) (h1 : y ≠ x) (h2 : y ≠ rev x) :
    Wit (n / 2) (half x) (hDiff x y) (gDiff x y) := by
  have hm := ((sameMoments_iff x y).1 hxy).1
  have hxy' : SameMoments x (rev y) := sameMoments_trans hxy (sameMoments_rev y)
  refine ⟨fun j hj => ?_, ?_, ?_, fun j hj1 hj2 => rows hxy j hj1 (by omega), fun j hj1 hj2 => ?_⟩
  · have := split_props hm j (by omega)
    rw [half_getD x j hj]
    refine ⟨?_, this.1⟩
    rw [this.2.1]; unfold vDiff; rw [bit_rev x j (by omega)]
  · apply Classical.byContradiction; intro hno
    apply h1; apply (word_ext _).symm; intro j hj
    have : hDiff x y j = 0 := by
      apply Classical.byContradiction; intro hne
      obtain ⟨i, hi, hne'⟩ := antisym_half (hDiff_antisym hm) j hj hne
      exact hno ⟨i, hi, hne'⟩
    unfold hDiff at this; omega
  · apply Classical.byContradiction; intro hno
    apply h2
    have : x = rev y := by
      apply word_ext; intro j hj
      have : gDiff x y j = 0 := by
        apply Classical.byContradiction; intro hne
        obtain ⟨i, hi, hne'⟩ := antisym_half (gDiff_antisym hm) j hj hne
        exact hno ⟨i, hi, hne'⟩
      unfold gDiff at this; omega
    rw [this, rev_rev]
  · have := rows hxy' j hj1 (by omega)
    rw [hDiff_rev, gDiff_rev] at this; exact this

end Moments
