import Moments.Mirror
/-!
# Fixed larger alphabets: the orientation step

For a word over `Fin a`, the record of the paper is the pair of moments of the indicator
word of every singleton `{c}` and every pair `{c, d}` of letters. Here we prove the
deterministic step: if each of these indicator words is determined up to reversal by its own
moments, then the joint record determines the word up to reversal.
-/

namespace Moments

/-- A word of length `n` over the alphabet `Fin a`. -/
abbrev AWord (a n : Nat) := Fin n → Fin a

/-- Reversal of a word over `Fin a`. -/
def arev {a n : Nat} (x : AWord a n) : AWord a n := fun i => x ⟨n - 1 - i.val, by omega⟩

/-- Indicator word of the set `{c, d}` of letters (`{c}` when `c = d`). -/
def pairInd {a n : Nat} (c d : Fin a) (x : AWord a n) : Word n :=
  fun i => decide (x i = c) || decide (x i = d)

/-- The joint record: both moments of the indicator of every singleton and every pair agree. -/
def JointSame {a n : Nat} (x y : AWord a n) : Prop :=
  ∀ c d : Fin a, SameMoments (pairInd c d x) (pairInd c d y)

theorem rev_ind {a n : Nat} (c d : Fin a) (x : AWord a n) : rev (pairInd c d x) = pairInd c d (arev x) := rfl

theorem eq_of_singletons {a n : Nat} {x y : AWord a n} (h : ∀ c, pairInd c c y = pairInd c c x) : y = x := by
  funext i
  have := congrFun (h (x i)) i
  simp [pairInd] at this; exact this

/-- **Orientation step for alphabets.** If no singleton or pair indicator word of `x` is
ambiguous for the two moments, then every word with the same joint record is `x` or its
reversal. -/
theorem alphabet_orientation {a n : Nat} (x y : AWord a n)
    (hx : ∀ c d : Fin a, ¬ AmbiguousMoments (pairInd c d x)) (hxy : JointSame x y) :
    y = x ∨ y = arev x := by
  have orient : ∀ c d, pairInd c d y = pairInd c d x ∨ pairInd c d y = pairInd c d (arev x) := by
    intro c d
    by_cases h1 : pairInd c d y = pairInd c d x
    · exact Or.inl h1
    by_cases h2 : pairInd c d y = pairInd c d (arev x)
    · exact Or.inr h2
    exact absurd ⟨pairInd c d y, hxy c d, h1, h2⟩ (hx c d)
  by_cases hyx : y = x
  · exact Or.inl hyx
  by_cases hyr : y = arev x
  · exact Or.inr hyr
  exfalso
  -- a singleton with the reversed orientation only
  have ⟨c, hc⟩ : ∃ c, pairInd c c y ≠ pairInd c c x := by
    apply Classical.byContradiction; intro hne
    exact hyx (eq_of_singletons (fun c => by
      apply Classical.byContradiction; intro h; exact hne ⟨c, h⟩))
  have ⟨d, hd⟩ : ∃ d, pairInd d d y ≠ pairInd d d (arev x) := by
    apply Classical.byContradiction; intro hne
    have : y = arev x := eq_of_singletons (fun c => by
      apply Classical.byContradiction; intro h; exact hne ⟨c, h⟩)
    exact hyr this
  have hcR : pairInd c c y = pairInd c c (arev x) := (orient c c).resolve_left hc
  have hdF : pairInd d d y = pairInd d d x := (orient d d).resolve_right hd
  -- pointwise facts about `y`
  have yc : ∀ i : Fin n, (y i = c) ↔ (arev x i = c) := by
    intro i; have := congrFun hcR i; simp [pairInd] at this; exact this
  have yd : ∀ i : Fin n, (y i = d) ↔ (x i = d) := by
    intro i; have := congrFun hdF i; simp [pairInd] at this; exact this
  rcases orient c d with hp | hp
  · -- then the indicator of `c` would be a palindrome
    apply hc; funext i
    have hpi := congrFun hp i
    simp only [pairInd, Bool.or_eq_true, decide_eq_true_eq] at hpi
    show (decide (y i = c) || decide (y i = c)) = (decide (x i = c) || decide (x i = c))
    have e1 := yc i; have e2 := yd i
    by_cases a1 : y i = c <;> by_cases a2 : x i = c <;> by_cases a3 : x i = d <;>
      by_cases a4 : y i = d <;> simp_all
  · -- then the indicator of `d` would be a palindrome
    apply hd; funext i
    have hpi := congrFun hp i
    simp only [pairInd, Bool.or_eq_true, decide_eq_true_eq] at hpi
    show (decide (y i = d) || decide (y i = d)) = (decide (arev x i = d) || decide (arev x i = d))
    have e1 := yc i; have e2 := yd i
    by_cases a1 : y i = c <;> by_cases a2 : arev x i = c <;> by_cases a3 : arev x i = d <;>
      by_cases a4 : y i = d <;> simp_all

end Moments
