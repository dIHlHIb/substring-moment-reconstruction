import Moments.Identity
/-!
# Section 3 of the paper: the rank estimate for a fixed `h`

Fix `h` with first nonzero entry at paper index `a` (0-based position `a - 1`). Call a paper
index `l` a pivot if `H_l ≠ 0`, or `l + a ≤ m` and `H_{l+a} = 0`.
* At a pivot, the rows of Section 3 determine `g_l` (hence `v_l = h_l + g_l`) from `h` and
  `g_1, …, g_{l-1}`: two collisions with the same `h` that agree before `l` agree at `l`.
* Among `1, …, m` there are at least `(m - a)/2` pivots.
Together this is the statement "rank at least `(m - a)/2`" of Section 3; the passage to the
probability bound `β^{(m-a)/2}` (conditioning on non-pivot coordinates) is not formalized.
-/

namespace Moments

/-- Pivot condition for the prefix sums `H` of a fixed `h` with first nonzero index `a`. -/
def IsPivot (H : Nat → Int) (a m l : Nat) : Prop := H l ≠ 0 ∨ (l + a ≤ m ∧ H (l + a) = 0)

instance (H : Nat → Int) (a m l : Nat) : Decidable (IsPivot H a m l) := by
  unfold IsPivot; exact inferInstance

/-- **Pivots determine the next entry.** Two collisions `(x, y)`, `(x', y')` with the same `h`
(first nonzero at 0-based position `a - 1`) whose `g` agree before 0-based position `l - 1`
also agree there, whenever `l` is a pivot. -/
theorem pivot_determines {n : Nat} {x y x' y' : Word n}
    (h1 : SameMoments x y) (h2 : SameMoments x' y')
    (hh : ∀ i, i < n → hDiff x y i = hDiff x' y' i)
    (a : Nat) (ha1 : 1 ≤ a) (ha : hDiff x y (a - 1) ≠ 0)
    (hlow : ∀ i, i < a - 1 → hDiff x y i = 0)
    (m l : Nat) (hm : m ≤ n) (hl1 : 1 ≤ l) (hlm : l ≤ m)
    (hpiv : IsPivot (pre (hDiff x y)) a m l)
    (hg : ∀ i, i < l - 1 → gDiff x y i = gDiff x' y' i) :
    gDiff x y (l - 1) = gDiff x' y' (l - 1) := by
  have hfun : hDiff x' y' = hDiff x y := by
    funext i
    by_cases hi : i < n
    · exact (hh i hi).symm
    · unfold hDiff bit; simp [hi]
  have Gagree : ∀ t, t ≤ l - 1 → pre (gDiff x y) t = pre (gDiff x' y') t := by
    intro t ht; unfold pre; exact sumTo_congr (fun i hi => hg i (by omega))
  have step : ∀ (f : Nat → Int), pre f l = pre f (l - 1) + f (l - 1) := by
    intro f; have := pre_succ f (l - 1); rwa [Nat.sub_add_cancel hl1] at this
  suffices hG : pre (gDiff x y) l = pre (gDiff x' y') l by
    have e1 := step (gDiff x y); have e2 := step (gDiff x' y')
    have := Gagree (l - 1) (Nat.le_refl _); omega
  rcases hpiv with hH | ⟨hla, hH⟩
  · have r1 := rows h1 l hl1 (by omega)
    have r2 := rows h2 l hl1 (by omega)
    rw [hfun] at r2
    have lhs : sumTo (fun i => hDiff x y i * pre (gDiff x y) (l - 1 - i)) (l - 1)
        = sumTo (fun i => hDiff x y i * pre (gDiff x' y') (l - 1 - i)) (l - 1) :=
      sumTo_congr (fun i hi => by rw [Gagree (l - 1 - i) (by omega)])
    rw [lhs, r2] at r1
    exact (Int.eq_of_mul_eq_mul_left hH r1).symm
  · have r1 := rows h1 (l + a) (by omega) (by omega)
    have r2 := rows h2 (l + a) (by omega) (by omega)
    rw [hfun] at r2
    rw [hH, Int.zero_mul] at r1 r2
    -- split the row at the first nonzero entry of `h`
    have split : ∀ (G : Nat → Int), (∀ t, t ≤ l - 1 → G t = pre (gDiff x y) t) →
        sumTo (fun i => hDiff x y i * G (l + a - 1 - i)) (l + a - 1)
          = hDiff x y (a - 1) * G l
            + sumTo (fun i => hDiff x y (a + i) * pre (gDiff x y) (l - 1 - i)) (l - 1) := by
      intro G hG
      have e : l + a - 1 = (a - 1) + ((l - 1) + 1) := by omega
      rw [e, sumTo_split, sumTo_succ']
      have z : sumTo (fun i => hDiff x y i * G (a - 1 + ((l - 1) + 1) - i)) (a - 1) = 0 :=
        sumTo_eq_zero (fun i hi => by rw [hlow i hi, Int.zero_mul])
      rw [z, Int.zero_add]
      have t1 : a - 1 + (l - 1 + 1) - (a - 1) = l := by omega
      rw [Nat.add_zero, t1]
      congr 1
      apply sumTo_congr; intro i hi
      have t2 : a - 1 + (i + 1) = a + i := by omega
      have t3 : a - 1 + (l - 1 + 1) - (a + i) = l - 1 - i := by omega
      rw [t2, t3, hG (l - 1 - i) (by omega)]
    rw [split (pre (gDiff x y)) (fun t _ => rfl)] at r1
    rw [split (pre (gDiff x' y')) (fun t ht => (Gagree t ht).symm)] at r2
    have : hDiff x y (a - 1) * pre (gDiff x y) l = hDiff x y (a - 1) * pre (gDiff x' y') l := by
      omega
    exact Int.eq_of_mul_eq_mul_left ha this

/-- **At least `(m - a)/2` pivots** among the paper indices `1, …, m`. -/
theorem pivot_count (H : Nat → Int) (a m : Nat) :
    ((m - a : Nat) : Int) ≤ 2 * sumTo (fun l => if IsPivot H a m (l + 1) then 1 else 0) m := by
  let P : Nat → Int := fun l => if IsPivot H a m (l + 1) then 1 else 0
  have nonneg : ∀ l, 0 ≤ P l := fun l => by simp only [P]; split <;> omega
  -- every pair `(l, l + a)` with `l + a ≤ m` contains a pivot
  have pair : ∀ l, l < m - a → 1 ≤ P l + P (a + l) := by
    intro l hl
    by_cases hz : H (l + 1 + a) = 0
    · have hp : IsPivot H a m (l + 1) := Or.inr ⟨by omega, hz⟩
      have e1 : P l = 1 := by simp only [P]; rw [if_pos hp]
      have := nonneg (a + l); omega
    · have hp : IsPivot H a m (a + l + 1) := Or.inl (by
        have e : a + l + 1 = l + 1 + a := by omega
        rw [e]; exact hz)
      have e1 : P (a + l) = 1 := by simp only [P]; rw [if_pos hp]
      have := nonneg l; omega
  by_cases ham : a ≤ m
  · have s := sumTo_split P a (m - a)
    have e : a + (m - a) = m := by omega
    rw [e] at s
    have low : sumTo P (m - a) ≤ sumTo P m := by
      have s2 := sumTo_split P (m - a) a
      have e2 : m - a + a = m := by omega
      rw [e2] at s2
      have : 0 ≤ sumTo (fun i => P (m - a + i)) a := by
        have : ∀ k, 0 ≤ sumTo (fun i => P (m - a + i)) k := by
          intro k; induction k with
          | zero => simp
          | succ k ih => rw [sumTo_succ]; have := nonneg (m - a + k); omega
        exact this a
      omega
    have nn : 0 ≤ sumTo P a := by
      have : ∀ k, 0 ≤ sumTo P k := by
        intro k; induction k with
        | zero => simp
        | succ k ih => rw [sumTo_succ]; have := nonneg k; omega
      exact this a
    have pairs : ((m - a : Nat) : Int) ≤ sumTo P (m - a) + sumTo (fun i => P (a + i)) (m - a) := by
      rw [← sumTo_add]
      have : ∀ k, k ≤ m - a → (k : Int) ≤ sumTo (fun i => P i + P (a + i)) k := by
        intro k hk; induction k with
        | zero => simp
        | succ k ih => rw [sumTo_succ]; have := pair k (by omega); have := ih (by omega); omega
      exact this (m - a) (Nat.le_refl _)
    show ((m - a : Nat) : Int) ≤ 2 * sumTo P m
    omega
  · have : m - a = 0 := by omega
    rw [this]
    have : ∀ k, 0 ≤ sumTo P k := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [sumTo_succ]; have := nonneg k; omega
    have := this m
    show ((0 : Nat) : Int) ≤ 2 * sumTo P m
    omega

end Moments
