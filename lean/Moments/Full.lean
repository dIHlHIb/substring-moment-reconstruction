import Moments.Mirror
/-!
# Full composition data determine the two moments
-/

namespace Moments

theorem win_bit_bounds {n : Nat} (x : Word n) (i k : Nat) :
    0 ≤ win (bit x) i k ∧ win (bit x) i k ≤ k := by
  induction k with
  | zero => simp [win_zero]
  | succ k ih =>
    unfold win at *; rw [sumTo_succ]
    have := bit_nonneg x (i + k); have := bit_le_one x (i + k); omega

theorem sum_single (F : Int → Int) (a : Int) : ∀ K : Nat, 0 ≤ a → a < K →
    sumTo (fun w => if a = (w : Int) then F w else 0) K = F a := by
  intro K
  induction K with
  | zero => intros; omega
  | succ K ih =>
    intro h0 h1
    rw [sumTo_succ]
    by_cases hK : a = (K : Int)
    · have : sumTo (fun w => if a = (w : Int) then F w else 0) K = 0 :=
        sumTo_eq_zero (fun w hw => by
          have : a ≠ (w : Int) := by omega
          simp [this])
      rw [this, if_pos hK, hK]; omega
    · rw [ih h0 (by omega), if_neg hK]; omega

/-- Summing any function of the window weights through the weight histogram. -/
theorem sum_by_count {n : Nat} (x : Word n) (k : Nat) (F : Int → Int) :
    sumTo (fun i => F (win (bit x) i k)) (n + 1 - k)
      = sumTo (fun w => F w * windowCount x k w) (k + 1) := by
  have step : ∀ i, F (win (bit x) i k)
      = sumTo (fun w => if win (bit x) i k = (w : Int) then F w else 0) (k + 1) := by
    intro i
    have b := win_bit_bounds x i k
    rw [sum_single F _ (k + 1) b.1 (by omega)]
  rw [sumTo_congr (fun i _ => step i), sumTo_comm]
  apply sumTo_congr; intro w _
  unfold windowCount; rw [← sumTo_mul_left]
  apply sumTo_congr; intro i _
  by_cases h : win (bit x) i k = (w : Int) <;> simp [h]

/-- Full composition data give both recorded numbers at every length. -/
theorem sameFull_sameMoments {n : Nat} {x y : Word n} (h : SameFull x y) : SameMoments x y := by
  intro k h1 h2
  constructor
  · have ex := sum_by_count x k (fun w => w)
    have ey := sum_by_count y k (fun w => w)
    unfold momA; simp only at ex ey; rw [ex, ey]
    exact sumTo_congr (fun w _ => by rw [h k h1 h2 w])
  · have ex := sum_by_count x k (fun w => w * w)
    have ey := sum_by_count y k (fun w => w * w)
    unfold momB; simp only at ex ey; rw [ex, ey]
    exact sumTo_congr (fun w _ => by rw [h k h1 h2 w])

/-- Ambiguity for full data implies ambiguity for the two moments. -/
theorem ambiguousFull_moments {n : Nat} {x : Word n} (h : AmbiguousFull x) : AmbiguousMoments x := by
  obtain ⟨y, hy, h1, h2⟩ := h
  exact ⟨y, sameFull_sameMoments hy, h1, h2⟩

end Moments
