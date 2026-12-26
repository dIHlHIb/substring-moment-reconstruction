import Moments.Measure
/-!
# Two counting bounds for weighted ternary vectors

* Pivot bound: if, inside an event, every pivot coordinate is determined by the earlier
  coordinates, the event has weight at most `B^p Q^(k-p)` (`p` pivots, `B` the largest atom,
  `Q` the total weight of one coordinate).
* Label count: summing over all `σ ∈ {-1,0,1}^r` with `σ_j ∈ {0, p_j}` gives
  `(ω 0 + 2 ω(-1) + 2 ω 1)^r`.
-/

namespace Moments

open Classical

/-- Indicator of a proposition. -/
noncomputable def ind (P : Prop) : Nat := if P then 1 else 0

theorem ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split <;> omega

/-- Number of `j < k` with `Piv j`. -/
noncomputable def pcount (Piv : Nat → Prop) : Nat → Nat
  | 0 => 0
  | k + 1 => pcount Piv k + ind (Piv k)

theorem pcount_succ' (Piv : Nat → Prop) : ∀ k,
    pcount Piv (k + 1) = ind (Piv 0) + pcount (fun j => Piv (j + 1)) k := by
  intro k; induction k with
  | zero => simp [pcount]
  | succ k ih => rw [pcount, ih, pcount]; omega

theorem pcount_le (Piv : Nat → Prop) : ∀ k, pcount Piv k ≤ k := by
  intro k; induction k with
  | zero => simp [pcount]
  | succ k ih => have := ind_le_one (Piv k); simp only [pcount]; omega

theorem getD_cons_succ (t : Int) (l : List Int) (j : Nat) : (t :: l).getD (j + 1) 0 = l.getD j 0 := rfl

/-- **Pivot bound.** -/
theorem tmass_pivot (ω : Int → Nat) (B Q : Nat) (hB : ∀ t, ω t ≤ B) (hQ : tri ω ≤ Q) :
    ∀ (k : Nat) (Piv : Nat → Prop) (E : List Int → Prop),
    (∀ l l', Tern k l → Tern k l' → E l → E l' → ∀ j, j < k → Piv j →
        l.take j = l'.take j → l.getD j 0 = l'.getD j 0) →
    tmass ω k (fun l => ind (E l)) ≤ B ^ pcount Piv k * Q ^ (k - pcount Piv k) := by
  intro k; induction k with
  | zero => intro Piv E _; simp [tmass, pcount]; exact ind_le_one _
  | succ k ih =>
    intro Piv E hdet
    have hsub : ∀ t, (t = -1 ∨ t = 0 ∨ t = 1) →
        tmass ω k (fun l => ind (E (t :: l)))
          ≤ B ^ pcount (fun j => Piv (j + 1)) k * Q ^ (k - pcount (fun j => Piv (j + 1)) k) := by
      intro t ht
      apply ih (fun j => Piv (j + 1)) (fun l => E (t :: l))
      intro l l' hl hl' he he' j hj hp htake
      have := hdet (t :: l) (t :: l') (tern_cons ht hl) (tern_cons ht hl') he he' (j + 1) (by omega)
        hp (by simp [htake])
      simpa using this
    rw [pcount_succ']
    let p := pcount (fun j => Piv (j + 1)) k
    have hp := pcount_le (fun j => Piv (j + 1)) k
    let X := B ^ p * Q ^ (k - p)
    have s1 := hsub (-1) (by omega); have s0 := hsub 0 (by omega); have s2 := hsub 1 (by omega)
    simp only [tmass, tri]
    by_cases h0 : Piv 0
    · -- at most one head value carries mass
      have hind : ind (Piv 0) = 1 := by simp [ind, h0]
      rw [hind]
      have e1 : 1 + p - (1 + p) = 0 := by omega
      have zero_of : ∀ t t', (t = -1 ∨ t = 0 ∨ t = 1) → (t' = -1 ∨ t' = 0 ∨ t' = 1) → t ≠ t' →
          tmass ω k (fun l => ind (E (t :: l))) ≠ 0 → tmass ω k (fun l => ind (E (t' :: l))) = 0 := by
        intro t t' ht ht' hne hnz
        apply Classical.byContradiction; intro hnz'
        have ex : ∀ s, tmass ω k (fun l => ind (E (s :: l))) ≠ 0 → ∃ l, Tern k l ∧ E (s :: l) := by
          intro s hs
          apply Classical.byContradiction; intro hno
          apply hs
          rw [tmass_congr ω k _ (fun _ => 0) (fun l hl => by
            simp only [ind]; rw [if_neg (fun h => hno ⟨l, hl, h⟩)])]
          exact tmass_zero ω k
        obtain ⟨l, hl, hE⟩ := ex t hnz
        obtain ⟨l', hl', hE'⟩ := ex t' hnz'
        have := hdet _ _ (tern_cons ht hl) (tern_cons ht' hl') hE hE' 0 (by omega) h0 (by simp)
        simp at this; exact hne this
      have m0 := Nat.mul_le_mul (hB (-1)) s1
      have m1 := Nat.mul_le_mul (hB 0) s0
      have m2 := Nat.mul_le_mul (hB 1) s2
      have eB : B ^ (1 + p) * Q ^ (k + 1 - (1 + p)) = B * X := by
        have : k + 1 - (1 + p) = k - p := by omega
        rw [this, Nat.pow_add, Nat.pow_one, Nat.mul_assoc]
      rw [eB]
      by_cases a : tmass ω k (fun l => ind (E ((-1) :: l))) = 0
      · by_cases b : tmass ω k (fun l => ind (E (0 :: l))) = 0
        · rw [a, b]; simp; exact m2
        · have c := zero_of 0 1 (by omega) (by omega) (by decide) b
          rw [a, c]; simp; exact m1
      · have b := zero_of (-1) 0 (by omega) (by omega) (by decide) a
        have c := zero_of (-1) 1 (by omega) (by omega) (by decide) a
        rw [b, c]; simp; exact m0
    · have hind : ind (Piv 0) = 0 := by simp [ind, h0]
      rw [hind, Nat.zero_add]
      have eQ : B ^ p * Q ^ (k + 1 - p) = Q * X := by
        have : k + 1 - p = (k - p) + 1 := by omega
        rw [this, Nat.pow_succ]; simp only [X, Nat.mul_comm, Nat.mul_left_comm]
      rw [eQ]
      have m0 : ω (-1) * tmass ω k (fun l => ind (E ((-1) :: l))) ≤ ω (-1) * X :=
        Nat.mul_le_mul_left _ s1
      have m1 : ω 0 * tmass ω k (fun l => ind (E (0 :: l))) ≤ ω 0 * X := Nat.mul_le_mul_left _ s0
      have m2 : ω 1 * tmass ω k (fun l => ind (E (1 :: l))) ≤ ω 1 * X := Nat.mul_le_mul_left _ s2
      have : (ω (-1) + ω 0 + ω 1) * X ≤ Q * X := Nat.mul_le_mul_right X hQ
      simp only [Nat.add_mul] at this
      show ω (-1) * _ + ω 0 * _ + ω 1 * _ ≤ Q * X
      omega

end Moments

namespace Moments
open Classical

/-- `σ_j ∈ {0, p_j}` for all `j < r`. -/
def ValidLab (r : Nat) (p σ : List Int) : Prop := ∀ j, j < r → σ.getD j 0 = 0 ∨ σ.getD j 0 = p.getD j 0

/-- Number of valid labels of length `r` for `p`. -/
noncomputable def cnt (r : Nat) (p : List Int) : Nat := tmass (fun _ => 1) r (fun σ => ind (ValidLab r p σ))

theorem validLab_cons (r : Nat) (t s : Int) (p σ : List Int) :
    ValidLab (r + 1) (t :: p) (s :: σ) ↔ (s = 0 ∨ s = t) ∧ ValidLab r p σ := by
  constructor
  · intro h
    refine ⟨h 0 (by omega), fun j hj => ?_⟩
    have := h (j + 1) (by omega); simpa using this
  · rintro ⟨h0, h⟩ j hj
    cases j with
    | zero => simpa using h0
    | succ j => have := h j (by omega); simpa using this

theorem cnt_cons (r : Nat) (t : Int) (p : List Int) (ht : t = -1 ∨ t = 0 ∨ t = 1) :
    cnt (r + 1) (t :: p) = (if t = 0 then 1 else 2) * cnt r p := by
  unfold cnt
  simp only [tmass, tri]
  have e : ∀ s : Int, tmass (fun _ => 1) r (fun σ => ind (ValidLab (r + 1) (t :: p) (s :: σ)))
      = ind (s = 0 ∨ s = t) * tmass (fun _ => 1) r (fun σ => ind (ValidLab r p σ)) := by
    intro s
    rw [← tmass_mul_left]
    apply tmass_congr; intro σ _
    simp only [ind]
    by_cases h1 : (s = 0 ∨ s = t) <;> by_cases h2 : ValidLab r p σ <;>
      simp [validLab_cons, h1, h2]
  rw [e, e, e]
  rcases ht with rfl | rfl | rfl <;> simp [ind] <;> omega

theorem tmass_cnt (ω : Int → Nat) : ∀ r : Nat,
    tmass ω r (cnt r) = (ω 0 + 2 * ω (-1) + 2 * ω 1) ^ r := by
  intro r; induction r with
  | zero => simp [tmass, cnt, ind, ValidLab]
  | succ r ih =>
    simp only [tmass, tri]
    have e : ∀ t : Int, (t = -1 ∨ t = 0 ∨ t = 1) →
        tmass ω r (fun l => cnt (r + 1) (t :: l)) = (if t = 0 then 1 else 2) * tmass ω r (cnt r) := by
      intro t ht
      rw [← tmass_mul_left]
      exact tmass_congr ω r _ _ (fun l _ => cnt_cons r t l ht)
    rw [e (-1) (by omega), e 0 (by omega), e 1 (by omega), ih, Nat.pow_succ]
    simp only [show ((-1 : Int) = 0) = False from by decide, if_false, if_true,
      show ((1 : Int) = 0) = False from by decide]
    generalize (ω 0 + 2 * ω (-1) + 2 * ω 1) ^ r = X
    simp only [Nat.one_mul, Nat.mul_add]
    ac_rfl

theorem getD_append_left (p t : List Int) (j : Nat) (hj : j < p.length) :
    (p ++ t).getD j 0 = p.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem cnt_append (r : Nat) (p t : List Int) (hp : r ≤ p.length) : cnt r (p ++ t) = cnt r p := by
  unfold cnt
  apply tmass_congr; intro σ _
  unfold ValidLab
  have : ∀ j, j < r → (p ++ t).getD j 0 = p.getD j 0 := fun j hj => getD_append_left p t j (by omega)
  simp only [ind]
  congr 1
  apply propext
  constructor
  · intro h j hj; rw [← this j hj]; exact h j hj
  · intro h j hj; rw [this j hj]; exact h j hj

theorem take_append_of_length {p t : List Int} {s : Nat} (hp : p.length = s) : (p ++ t).take s = p := by
  subst hp; simp

/-- **Label count bound**: the count of completions of a prefix (see `lean/README.md`). -/
theorem tmass_labels (ω : Int → Nat) (B : Nat) (hB : ∀ t, ω t ≤ B) (m r s : Nat)
    (hrs : r ≤ s) (hsm : s ≤ m) (E : List Int → Prop) (Rel : List Int → List Int → Prop)
    (H1 : ∀ u, Tern m u → E u → ∃ σ, Tern r σ ∧ Rel u σ)
    (H2 : ∀ u σ, Rel u σ → ValidLab r u σ)
    (H3 : ∀ u u' σ, Tern m u → Tern m u' → Rel u σ → Rel u' σ → u.take s = u'.take s → u = u') :
    tmass ω m (fun u => ind (E u))
      ≤ (ω 0 + 2 * ω (-1) + 2 * ω 1) ^ r * tri ω ^ (s - r) * B ^ (m - s) := by
  have step1 : tmass ω m (fun u => ind (E u))
      ≤ tmass ω m (fun u => tmass (fun _ => 1) r (fun σ => ind (Rel u σ))) := by
    apply tmass_mono; intro u hu
    by_cases hE : E u
    · obtain ⟨σ, hσ, hR⟩ := H1 u hu hE
      -- the sum over labels is at least the term at `σ`
      have pos : 1 ≤ tmass (fun _ => 1) r (fun σ' => ind (Rel u σ')) := by
        have key : ∀ (k : Nat) (G : List Int → Nat) (σ : List Int), Tern k σ → 1 ≤ G σ →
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
        exact key r _ σ hσ (by simp [ind, hR])
      simp [ind, hE]; exact pos
    · simp [ind, hE]
  rw [tmass_comm] at step1
  have step2 : ∀ σ, Tern r σ → tmass ω m (fun u => ind (Rel u σ))
      ≤ tmass ω s (fun p => ind (ValidLab r p σ)) * B ^ (m - s) := by
    intro σ _
    have sp := tmass_split ω s (m - s) (fun u => ind (Rel u σ))
    rw [show s + (m - s) = m from by omega] at sp
    rw [sp, Nat.mul_comm, ← tmass_mul_left]
    apply tmass_mono; intro p hp
    by_cases hv : ∃ t, Tern (m - s) t ∧ Rel (p ++ t) σ
    · obtain ⟨t, ht, hR⟩ := hv
      have hval : ValidLab r p σ := by
        intro j hj
        have := H2 _ _ hR j hj
        rwa [getD_append_left p t j (by rw [hp.1]; omega)] at this
      have : tmass ω (m - s) (fun t => ind (Rel (p ++ t) σ)) ≤ B ^ (m - s) := by
        apply tmass_le_of_le_one ω B hB _ _ (fun _ _ => ind_le_one _)
        intro l l' hl hl' a b
        have ha : Rel (p ++ l) σ := by simp only [ind] at a; split at a <;> simp_all
        have hb : Rel (p ++ l') σ := by simp only [ind] at b; split at b <;> simp_all
        have tern_app : ∀ q, Tern (m - s) q → Tern m (p ++ q) := by
          intro q hq
          exact ⟨by simp [hp.1, hq.1]; omega, by
            intro x hx; simp at hx; rcases hx with hx | hx; exact hp.2 x hx; exact hq.2 x hx⟩
        have := H3 _ _ σ (tern_app l hl) (tern_app l' hl') ha hb
          (by rw [take_append_of_length hp.1, take_append_of_length hp.1])
        simpa using this
      have hv1 : ind (ValidLab r p σ) = 1 := by simp [ind, hval]
      rw [hv1, Nat.mul_one]; exact this
    · have : tmass ω (m - s) (fun t => ind (Rel (p ++ t) σ)) = 0 := by
        rw [tmass_congr ω (m - s) _ (fun _ => 0) (fun t ht => by
          simp only [ind]; rw [if_neg (fun h => hv ⟨t, ht, h⟩)])]
        exact tmass_zero ω _
      rw [this]; exact Nat.zero_le _
  have step3 := tmass_mono (fun _ => 1) r _ _ step2
  have e1 : tmass (fun _ => 1) r (fun σ => tmass ω s (fun p => ind (ValidLab r p σ)) * B ^ (m - s))
      = B ^ (m - s) * tmass ω s (cnt r) := by
    rw [← tmass_mul_left]
    have : tmass (fun _ => 1) r (fun σ => tmass ω s (fun p => ind (ValidLab r p σ)) * B ^ (m - s))
        = tmass (fun _ => 1) r (fun σ => B ^ (m - s) * tmass ω s (fun p => ind (ValidLab r p σ))) :=
      tmass_congr _ _ _ _ (fun _ _ => Nat.mul_comm _ _)
    rw [this, tmass_mul_left, tmass_comm, tmass_mul_left]; rfl
  have e2 : tmass ω s (cnt r) = tri ω ^ (s - r) * (ω 0 + 2 * ω (-1) + 2 * ω 1) ^ r := by
    have sp := tmass_split ω r (s - r) (cnt r)
    rw [show r + (s - r) = s from by omega] at sp
    rw [sp, ← tmass_cnt ω r, ← tmass_mul_left]
    apply tmass_congr; intro p hp
    rw [tmass_congr ω (s - r) _ (fun _ => cnt r p) (fun t _ => cnt_append r p t (by rw [hp.1]; exact Nat.le_refl _)),
      tmass_const]
  rw [e1, e2] at step3
  have := Nat.le_trans step1 step3
  calc tmass ω m (fun u => ind (E u)) ≤ B ^ (m - s) * (tri ω ^ (s - r) * (ω 0 + 2 * ω (-1) + 2 * ω 1) ^ r) := this
    _ = (ω 0 + 2 * ω (-1) + 2 * ω 1) ^ r * tri ω ^ (s - r) * B ^ (m - s) := by
      simp only [Nat.mul_comm, Nat.mul_left_comm]

end Moments
