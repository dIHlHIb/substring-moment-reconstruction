import Moments.Assign
/-!
# The two bounds for one assignment

* (label bound) `W ≤ (B + 4ac)^r Q^(s-r) B^(m-s)` when `r ≤ s`;
* (pivot bound, Section 3) `W ≤ 3^r B^p Q^(m-p)` with `p = ⌈(m-r)/2⌉`;
where `W` is the weight of the half vectors admitting a split consistent with the assignment,
`B = a² + c²`, `Q = (a + c)²`.
-/

namespace Moments
open Classical

theorem wit_g_tern {m : Nat} {u : List Int} {h g : Nat → Int} (w : Wit m u h g) (hu : Tern m u) :
    ∀ j, j < m → g j = -1 ∨ g j = 0 ∨ g j = 1 := fun j hj => (wit_tern (wit_symm w) hu j hj).2

theorem wit_h_tern {m : Nat} {u : List Int} {h g : Nat → Int} (w : Wit m u h g) (hu : Tern m u) :
    ∀ j, j < m → h j = -1 ∨ h j = 0 ∨ h j = 1 := fun j hj => (wit_tern w hu j hj).2

theorem bound_labels (a c m : Nat) (A : Assignment m) (hrs : A.r ≤ A.s) :
    tmass (hw a c) m (fun u => ind (A.Ev u))
      ≤ (hw a c 0 + 2 * hw a c (-1) + 2 * hw a c 1) ^ A.r * tri (hw a c) ^ (A.s - A.r)
        * (a * a + c * c) ^ (m - A.s) := by
  apply tmass_labels (hw a c) (a * a + c * c) (hw_le a c) m A.r A.s hrs A.hs A.Ev
    (fun u σ => ∃ h g, Wit m u h g ∧ A.V h ∧ A.W g ∧ σ = (List.range A.r).map h)
  · rintro u hu ⟨h, g, w, hv, hwg⟩
    exact ⟨_, tern_range_map A.hr h (wit_h_tern w hu), h, g, w, hv, hwg, rfl⟩
  · rintro u σ ⟨h, g, w, -, -, rfl⟩ j hj
    rw [getD_range_map _ _ _ hj]
    have ⟨e1, e2⟩ := w.1 j (by have := A.hr; omega)
    rcases Int.mul_eq_zero.mp e2 with z | z
    · exact Or.inl z
    · exact Or.inr (by omega)
  · rintro u u' σ hu hu' ⟨h, g, w, hv, hwg, rfl⟩ ⟨h', g', w', hv', hwg', hσ⟩ htake
    have hh : ∀ j, j < m → h j = h' j :=
      A.injV h h' hv hv' (wit_h_tern w hu) (wit_h_tern w' hu') (fun j hj => by
        have := congrArg (fun l => l.getD j 0) hσ
        simp only at this
        rwa [getD_range_map _ _ _ hj, getD_range_map _ _ _ hj] at this)
    have hg : ∀ j, j < m → g j = g' j :=
      A.injW g g' hwg hwg' (wit_g_tern w hu) (wit_g_tern w' hu') (fun j hj => by
        have e1 := (w.1 j (by have := A.hs; omega)).1
        have e2 := (w'.1 j (by have := A.hs; omega)).1
        have e3 := congrArg (fun l => l.getD j 0) htake
        simp only at e3
        rw [getD_take_lt _ _ _ hj, getD_take_lt _ _ _ hj] at e3
        have := hh j (by have := A.hs; omega)
        omega)
    apply list_ext_tern hu hu'
    intro j hj
    have e1 := (w.1 j hj).1; have e2 := (w'.1 j hj).1
    have := hh j hj; have := hg j hj; omega

theorem ind_int (P : Prop) [Decidable P] : ((ind P : Nat) : Int) = if P then 1 else 0 := by
  unfold ind; by_cases h : P <;> simp [h]

theorem pcount_eq_sum (P : Nat → Prop) [DecidablePred P] : ∀ k,
    ((pcount P k : Nat) : Int) = sumTo (fun l => if P l then 1 else 0) k := by
  intro k; induction k with
  | zero => rfl
  | succ k ih => simp only [pcount, sumTo_succ]; push_cast; rw [ih, ind_int]

theorem pow_mono_shift (B Q p d m : Nat) (hBQ : B ≤ Q) (hd : p + d ≤ m) :
    B ^ (p + d) * Q ^ (m - (p + d)) ≤ B ^ p * Q ^ (m - p) := by
  have e : m - p = d + (m - (p + d)) := by omega
  rw [e, Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_left hBQ d

theorem bound_pivots (a c m : Nat) (A : Assignment m) :
    tmass (hw a c) m (fun u => ind (A.Ev u))
      ≤ 3 ^ A.r * ((a * a + c * c) ^ ((m - A.r + 1) / 2)
        * ((a + c) * (a + c)) ^ (m - (m - A.r + 1) / 2)) := by
  let B := a * a + c * c
  let Q := (a + c) * (a + c)
  let p0 := (m - A.r + 1) / 2
  let EvT : List Int → List Int → Prop := fun τ u =>
    ∃ h g, Wit m u h g ∧ A.V h ∧ A.W g ∧ ∀ j, j < A.r → h j = τ.getD j 0
  have step1 : tmass (hw a c) m (fun u => ind (A.Ev u))
      ≤ tmass (hw a c) m (fun u => tmass (fun _ => 1) A.r (fun τ => ind (EvT τ u))) := by
    apply tmass_mono; intro u hu
    by_cases hE : A.Ev u
    · obtain ⟨h, g, w, hv, hwg⟩ := hE
      have := one_le_tmass_one A.r (fun τ => ind (EvT τ u)) _ (tern_range_map A.hr h (wit_h_tern w hu))
        (by simp only [ind]; rw [if_pos ⟨h, g, w, hv, hwg, fun j hj => (getD_range_map _ _ _ hj).symm⟩]
            exact Nat.le_refl 1)
      simp only [ind] at this ⊢; rw [if_pos ⟨h, g, w, hv, hwg⟩]; exact this
    · simp [ind, hE]
  rw [tmass_comm] at step1
  have step2 : ∀ τ, Tern A.r τ → tmass (hw a c) m (fun u => ind (EvT τ u)) ≤ B ^ p0 * Q ^ (m - p0) := by
    intro τ _
    by_cases hex : ∃ u, Tern m u ∧ EvT τ u
    · obtain ⟨u0, hu0, h0, g0, w0, hv0, hw0, hτ0⟩ := hex
      have ht0 := wit_h_tern w0 hu0
      obtain ⟨j0, ⟨hj0m, hj0⟩, hmin⟩ := exists_min (fun j => j < m ∧ h0 j ≠ 0) _ w0.2.1.choose_spec
      have hlow : ∀ i, i < j0 → h0 i = 0 := by
        intro i hi; apply Classical.byContradiction; intro hne
        exact hmin i hi ⟨by omega, hne⟩
      obtain ⟨jr, hjr, hjrm, hjrne⟩ := A.nonzero_prefix h0 hv0 ht0 w0.2.1
      have hj0r : j0 < A.r := by
        apply Classical.byContradiction; intro hno
        exact hjrne (hlow jr (by omega))
      let a1 := j0 + 1
      let Piv : Nat → Prop := fun j => IsPivot (pre h0) a1 m (j + 1)
      have same_h : ∀ u h g, Tern m u → Wit m u h g → A.V h → (∀ j, j < A.r → h j = τ.getD j 0) →
          ∀ j, j < m → h j = h0 j := by
        intro u h g hu w hv hτ
        exact A.injV h h0 hv hv0 (wit_h_tern w hu) ht0 (fun j hj => by rw [hτ j hj, hτ0 j hj])
      have det : ∀ l l', Tern m l → Tern m l' → EvT τ l → EvT τ l' → ∀ j, j < m → Piv j →
          l.take j = l'.take j → l.getD j 0 = l'.getD j 0 := by
        intro l l' hl hl' ⟨h, g, w, hv, _, hτ⟩ ⟨h', g', w', hv', _, hτ'⟩ j hj hp htake
        have e := same_h l h g hl w hv hτ
        have e' := same_h l' h' g' hl' w' hv' hτ'
        have R : RowsUp m h0 g := rowsUp_congr e w.2.2.2.1
        have R' : RowsUp m h0 g' := rowsUp_congr e' w'.2.2.2.1
        have hgg : ∀ i, i < j + 1 - 1 → g i = g' i := by
          intro i hi
          have a1' := (w.1 i (by omega)).1; have a2 := (w'.1 i (by omega)).1
          have a3 := congrArg (fun q => q.getD i 0) htake
          simp only at a3
          rw [getD_take_lt _ _ _ (by omega), getD_take_lt _ _ _ (by omega)] at a3
          have := e i (by omega); have := e' i (by omega); omega
        have := pivot_abs m h0 g g' R R' a1 (by omega) (by simpa [a1] using hj0)
          (fun i hi => hlow i (by simp [a1] at hi; omega)) (j + 1) (by omega) (by omega) hp hgg
        simp only [Nat.add_sub_cancel] at this
        have b1 := (w.1 j hj).1; have b2 := (w'.1 j hj).1
        have := e j hj; have := e' j hj; omega
      have hpiv := tmass_pivot (hw a c) B Q (hw_le a c) (by rw [tri_hw]; exact Nat.le_refl _) m Piv (EvT τ) det
      have hcount := pivot_count (pre h0) a1 m
      have hpc : ((pcount Piv m : Nat) : Int) = sumTo (fun l => if IsPivot (pre h0) a1 m (l + 1) then 1 else 0) m :=
        pcount_eq_sum Piv m
      have hge : p0 ≤ pcount Piv m := by
        have := A.hr
        have : ((m - a1 : Nat) : Int) ≤ 2 * ((pcount Piv m : Nat) : Int) := by rw [hpc]; exact hcount
        simp only [p0]; omega
      have hle := pcount_le Piv m
      have := pow_mono_shift B Q p0 (pcount Piv m - p0) m (B_le_Q a c) (by omega)
      rw [show p0 + (pcount Piv m - p0) = pcount Piv m from by omega] at this
      exact Nat.le_trans hpiv this
    · rw [tmass_congr (hw a c) m _ (fun _ => 0) (fun u hu => by
        simp only [ind]; rw [if_neg (fun h => hex ⟨u, hu, h⟩)])]
      rw [tmass_zero]; exact Nat.zero_le _
  have step3 := tmass_mono (fun _ => 1) A.r _ _ step2
  rw [tmass_const] at step3
  have t3 : tri (fun _ => 1) = 3 := rfl
  rw [t3] at step3
  exact Nat.le_trans step1 step3

end Moments
