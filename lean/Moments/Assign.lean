import Moments.Pivot
import Moments.Bridge
/-!
# One assignment: the two bounds of the counting argument

`Wit m u h g`: the half vector `u` splits as `h + g` with disjoint supports, both nonzero,
and the rows of Section 3 hold in both orders up to `m`.
-/

namespace Moments
open Classical

/-- Rows of Section 3 up to `m`: `Σ_{i<j-1} h_i G_{j-1-i} = H_j G_j` for `1 ≤ j ≤ m`. -/
def RowsUp (m : Nat) (h g : Nat → Int) : Prop :=
  ∀ j, 1 ≤ j → j ≤ m → sumTo (fun i => h i * pre g (j - 1 - i)) (j - 1) = pre h j * pre g j

/-- A nontrivial split of the half vector `u` obeying the rows. -/
def Wit (m : Nat) (u : List Int) (h g : Nat → Int) : Prop :=
  (∀ j, j < m → h j + g j = u.getD j 0 ∧ h j * g j = 0) ∧ (∃ j, j < m ∧ h j ≠ 0) ∧
  (∃ j, j < m ∧ g j ≠ 0) ∧ RowsUp m h g ∧ RowsUp m g h

theorem wit_symm {m : Nat} {u : List Int} {h g : Nat → Int} (w : Wit m u h g) : Wit m u g h := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := w
  exact ⟨fun j hj => ⟨by have := (h1 j hj).1; omega, by rw [Int.mul_comm]; exact (h1 j hj).2⟩,
    h3, h2, h5, h4⟩

theorem wit_tern {m : Nat} {u : List Int} {h g : Nat → Int} (w : Wit m u h g) (hu : Tern m u)
    (j : Nat) (hj : j < m) : (h j = 0 ∨ h j = u.getD j 0) ∧ (h j = -1 ∨ h j = 0 ∨ h j = 1) := by
  have ⟨e1, e2⟩ := w.1 j hj
  have hz : h j = 0 ∨ g j = 0 := Int.mul_eq_zero.mp e2
  have hu' : u.getD j 0 = -1 ∨ u.getD j 0 = 0 ∨ u.getD j 0 = 1 := by
    have : u.getD j 0 = u[j]'(by rw [hu.1]; exact hj) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hu.1]; exact hj)]
    rw [this]; exact hu.2 _ (List.getElem_mem _)
  rcases hz with hz | hz <;> omega

/-- Abstract form of the pivot lemma (`Pivot.lean`). -/
theorem pivot_abs (m : Nat) (h g g' : Nat → Int) (R : RowsUp m h g) (R' : RowsUp m h g')
    (a : Nat) (ha1 : 1 ≤ a) (ha : h (a - 1) ≠ 0) (hlow : ∀ i, i < a - 1 → h i = 0)
    (l : Nat) (hl1 : 1 ≤ l) (hlm : l ≤ m) (hpiv : IsPivot (pre h) a m l)
    (hg : ∀ i, i < l - 1 → g i = g' i) : g (l - 1) = g' (l - 1) := by
  have Gagree : ∀ t, t ≤ l - 1 → pre g t = pre g' t := by
    intro t ht; unfold pre; exact sumTo_congr (fun i hi => hg i (by omega))
  have step : ∀ (f : Nat → Int), pre f l = pre f (l - 1) + f (l - 1) := by
    intro f; have := pre_succ f (l - 1); rwa [Nat.sub_add_cancel hl1] at this
  suffices hG : pre g l = pre g' l by
    have e1 := step g; have e2 := step g'
    have := Gagree (l - 1) (Nat.le_refl _); omega
  rcases hpiv with hH | ⟨hla, hH⟩
  · have r1 := R l hl1 hlm
    have r2 := R' l hl1 hlm
    have lhs : sumTo (fun i => h i * pre g (l - 1 - i)) (l - 1)
        = sumTo (fun i => h i * pre g' (l - 1 - i)) (l - 1) :=
      sumTo_congr (fun i hi => by rw [Gagree (l - 1 - i) (by omega)])
    rw [lhs, r2] at r1
    exact (Int.eq_of_mul_eq_mul_left hH r1).symm
  · have r1 := R (l + a) (by omega) hla
    have r2 := R' (l + a) (by omega) hla
    rw [hH, Int.zero_mul] at r1 r2
    have split : ∀ (G : Nat → Int), (∀ t, t ≤ l - 1 → G t = pre g t) →
        sumTo (fun i => h i * G (l + a - 1 - i)) (l + a - 1)
          = h (a - 1) * G l + sumTo (fun i => h (a + i) * pre g (l - 1 - i)) (l - 1) := by
      intro G hG
      have e : l + a - 1 = (a - 1) + ((l - 1) + 1) := by omega
      rw [e, sumTo_split, sumTo_succ']
      have z : sumTo (fun i => h i * G (a - 1 + ((l - 1) + 1) - i)) (a - 1) = 0 :=
        sumTo_eq_zero (fun i hi => by rw [hlow i hi, Int.zero_mul])
      rw [z, Int.zero_add]
      have t1 : a - 1 + (l - 1 + 1) - (a - 1) = l := by omega
      rw [Nat.add_zero, t1]
      congr 1
      apply sumTo_congr; intro i hi
      have t2 : a - 1 + (i + 1) = a + i := by omega
      have t3 : a - 1 + (l - 1 + 1) - (a + i) = l - 1 - i := by omega
      rw [t2, t3, hG (l - 1 - i) (by omega)]
    rw [split (pre g) (fun t _ => rfl)] at r1
    rw [split (pre g') (fun t ht => (Gagree t ht).symm)] at r2
    have : h (a - 1) * pre g l = h (a - 1) * pre g' l := by omega
    exact Int.eq_of_mul_eq_mul_left ha this

end Moments

namespace Moments
open Classical

theorem one_le_tmass_one : ∀ (k : Nat) (G : List Int → Nat) (σ : List Int), Tern k σ → 1 ≤ G σ →
    1 ≤ tmass (fun _ => 1) k G := by
  intro k; induction k with
  | zero => intro G σ hσ h; have : σ = [] := List.eq_nil_of_length_eq_zero hσ.1
            subst this; simpa [tmass] using h
  | succ k ih =>
    intro G σ hσ h
    match σ, hσ with
    | x :: xs, hσ =>
      have hxs : Tern k xs := ⟨by simpa using hσ.1, fun y hy => hσ.2 y (by simp [hy])⟩
      have hx := hσ.2 x (by simp)
      have := ih (fun l => G (x :: l)) xs hxs h
      simp only [tmass, tri, Nat.one_mul]
      rcases hx with rfl | rfl | rfl <;> omega

theorem getD_take_lt (u : List Int) (i j : Nat) (h : i < j) : (u.take j).getD i 0 = u.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, h]

theorem list_ext_tern {m : Nat} {u u' : List Int} (hu : Tern m u) (hu' : Tern m u')
    (h : ∀ j, j < m → u.getD j 0 = u'.getD j 0) : u = u' := by
  apply List.ext_getElem (by rw [hu.1, hu'.1])
  intro j h1 h2
  have := h j (by rw [← hu.1]; exact h1)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

theorem tern_range_map {m r : Nat} (hr : r ≤ m) (h : Nat → Int)
    (ht : ∀ j, j < m → h j = -1 ∨ h j = 0 ∨ h j = 1) : Tern r ((List.range r).map h) := by
  refine ⟨by simp, ?_⟩
  intro x hx; simp at hx; obtain ⟨j, hj, rfl⟩ := hx; exact ht j (by omega)

theorem getD_range_map (r : Nat) (h : Nat → Int) (j : Nat) (hj : j < r) :
    ((List.range r).map h).getD j 0 = h j := by
  simp [List.getD_eq_getElem?_getD, hj]

theorem exists_min (P : Nat → Prop) : ∀ n, P n → ∃ j, P j ∧ ∀ i, i < j → ¬ P i := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases h : ∃ i, i < n ∧ P i
    · obtain ⟨i, hi, hPi⟩ := h; exact ih i hi hPi
    · exact ⟨n, hn, fun i hi hP => h ⟨i, hi, hP⟩⟩

theorem rowsUp_congr {m : Nat} {h h' g : Nat → Int} (e : ∀ j, j < m → h j = h' j) (R : RowsUp m h g) :
    RowsUp m h' g := by
  intro j h1 h2
  have := R j h1 h2
  have s1 : sumTo (fun i => h i * pre g (j - 1 - i)) (j - 1) = sumTo (fun i => h' i * pre g (j - 1 - i)) (j - 1) :=
    sumTo_congr (fun i hi => by rw [e i (by omega)])
  have s2 : pre h j = pre h' j := sumTo_congr (fun i hi => e i (by omega))
  rw [← s1, ← s2]; exact this

theorem ac_le (a c : Nat) : a * c ≤ a * a + c * c := by
  by_cases h : a ≤ c
  · have := Nat.mul_le_mul_right c h; omega
  · have := Nat.mul_le_mul_left a (show c ≤ a by omega); omega

theorem hw_le (a c : Nat) (t : Int) : hw a c t ≤ a * a + c * c := by
  unfold hw; split; exact Nat.le_refl _; exact ac_le a c

theorem B_le_Q (a c : Nat) : a * a + c * c ≤ (a + c) * (a + c) := by
  simp only [Nat.add_mul, Nat.mul_add]; omega

/-- An assignment: two classes of half vectors, determined by their first `r`, resp. `s`,
coordinates, both containing zero. -/
structure Assignment (m : Nat) where
  V : (Nat → Int) → Prop
  W : (Nat → Int) → Prop
  r : Nat
  s : Nat
  injV : ∀ h h', V h → V h' → (∀ j, j < m → h j = -1 ∨ h j = 0 ∨ h j = 1) →
    (∀ j, j < m → h' j = -1 ∨ h' j = 0 ∨ h' j = 1) → (∀ j, j < r → h j = h' j) → ∀ j, j < m → h j = h' j
  injW : ∀ g g', W g → W g' → (∀ j, j < m → g j = -1 ∨ g j = 0 ∨ g j = 1) →
    (∀ j, j < m → g' j = -1 ∨ g' j = 0 ∨ g' j = 1) → (∀ j, j < s → g j = g' j) → ∀ j, j < m → g j = g' j
  zeroV : V (fun _ => 0)
  zeroW : W (fun _ => 0)
  hr : r ≤ m
  hs : s ≤ m

/-- The event that the half vector has a nontrivial split consistent with the assignment. -/
def Assignment.Ev {m : Nat} (A : Assignment m) (u : List Int) : Prop :=
  ∃ h g, Wit m u h g ∧ A.V h ∧ A.W g

/-- Swap the two sides. -/
def Assignment.swap {m : Nat} (A : Assignment m) : Assignment m :=
  ⟨A.W, A.V, A.s, A.r, A.injW, A.injV, A.zeroW, A.zeroV, A.hs, A.hr⟩

theorem Assignment.ev_swap {m : Nat} (A : Assignment m) (u : List Int) : A.swap.Ev u ↔ A.Ev u := by
  constructor
  · rintro ⟨h, g, w, hv, hw⟩; exact ⟨g, h, wit_symm w, hw, hv⟩
  · rintro ⟨h, g, w, hv, hw⟩; exact ⟨g, h, wit_symm w, hw, hv⟩

/-- A nonzero member of `V` is nonzero among its first `r` coordinates. -/
theorem Assignment.nonzero_prefix {m : Nat} (A : Assignment m) (h : Nat → Int) (hv : A.V h)
    (ht : ∀ j, j < m → h j = -1 ∨ h j = 0 ∨ h j = 1) (hnz : ∃ j, j < m ∧ h j ≠ 0) :
    ∃ j, j < A.r ∧ j < m ∧ h j ≠ 0 := by
  apply Classical.byContradiction; intro hno
  obtain ⟨j, hj, hne⟩ := hnz
  have := A.injV h (fun _ => 0) hv A.zeroV ht (fun _ _ => Or.inr (Or.inl rfl))
    (fun i hi => by
      apply Classical.byContradiction; intro hne'
      exact hno ⟨i, hi, by have := A.hr; omega, hne'⟩) j hj
  exact hne this

end Moments
