import Moments.Poly
/-!
# Factorization in `P3`: irreducible polynomials are prime

`irr_prime` uses division with remainder and induction on the degree. `factorization` writes a
nonzero polynomial as a constant times a product of irreducible ones. `distribute`: if a product
of irreducibles divides `a b`, its factors can be divided between `a` and `b`.
-/

namespace Moments
open Classical

/-- Divisibility in `P3`. -/
def Dv (a b : P3) : Prop := ∃ q : P3, b = a * q

/-- `f` is irreducible: positive degree, and in every factorization one factor is constant. -/
def Irr (f : P3) : Prop :=
  (∃ d, 1 ≤ d ∧ Deg f d) ∧ ∀ a b : P3, f = a * b → ∀ i j, Deg a i → Deg b j → i = 0 ∨ j = 0

theorem dv_of_dv_add {f x y : P3} (h : Dv f (x + y)) (hx : Dv f x) : Dv f y := by
  obtain ⟨u, hu⟩ := h; obtain ⟨v, hv⟩ := hx
  refine ⟨u + -v, ?_⟩
  rw [mul_add3, mul_neg3, ← hu, ← hv]
  apply P3.ext'; intro i; simp only [add_coef, neg_coef]; omega

theorem dv_mul_left {f x : P3} (c : P3) (h : Dv f x) : Dv f (c * x) := by
  obtain ⟨u, hu⟩ := h; exact ⟨c * u, by rw [hu]; ac_rfl⟩

/-- **Irreducible polynomials are prime.** -/
theorem irr_prime {f b : P3} (hf : Irr f) (hb : ¬ Dv f b) : ∀ (k : Nat) (a : P3), (∀ i, k ≤ i → a.1 i = 0) →
    Dv f (a * b) → Dv f a := by
  obtain ⟨⟨e, he1, he⟩, hirr⟩ := hf
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro a ha hab
    rcases deg_below k a ha with h0 | ⟨d, hdk, hd⟩
    · exact ⟨zero3, by rw [h0, mul_zero3]⟩
    by_cases hde : e ≤ d
    · -- replace `a` by its remainder modulo `f`
      obtain ⟨q, r, hq, hr⟩ := division f e he k a ha
      have h1 : Dv f (r * b) := by
        rw [hq, add_mul3] at hab
        exact dv_of_dv_add hab ⟨q * b, by ac_rfl⟩
      obtain ⟨u, hu⟩ := ih e (by omega) r hr h1
      exact ⟨q + u, by rw [hq, hu, mul_add3, mul_comm3 q f]⟩
    · by_cases hd0 : d = 0
      · subst hd0
        exfalso; apply hb
        have := dv_mul_left a hab
        rwa [← mul_assoc3, unit_sq hd, one_mul3] at this
      · -- divide `f` by `a`
        obtain ⟨q, r, hq, hr⟩ := division a d hd (e + 1) f (fun i hi => he.2 i (by omega))
        have h1 : Dv f (r * b) := by
          have h2 : Dv f (q * a * b + r * b) := ⟨b, by rw [← add_mul3, ← hq]⟩
          exact dv_of_dv_add h2 (by rw [mul_assoc3]; exact dv_mul_left q hab)
        have h3 : Dv f r := ih d hdk r hr h1
        exfalso
        rcases deg_below d r hr with h0 | ⟨j, hj, hjd⟩
        · -- `f = q a` contradicts irreducibility
          rw [h0, add_comm3, zero_add3] at hq
          rcases deg_exists q with hq0 | ⟨i, hi⟩
          · rw [hq0, mul_comm3, mul_zero3] at hq
            rw [hq] at he; exact not_deg_zero _ he
          · have hsum := deg_unique he (by rw [hq]; exact deg_mul hi hd)
            rcases hirr q a hq i d hi hd with h | h <;> omega
        · obtain ⟨u, hu⟩ := h3
          rcases deg_exists u with hu0 | ⟨i, hi⟩
          · rw [hu0, mul_zero3] at hu; rw [hu] at hjd; exact not_deg_zero _ hjd
          · have := deg_unique hjd (by rw [hu]; exact deg_mul he hi)
            omega

/-- Product of a list of polynomials. -/
def prod3 : List P3 → P3
  | [] => one3
  | f :: L => f * prod3 L

theorem prod3_append (L M : List P3) : prod3 (L ++ M) = prod3 L * prod3 M := by
  induction L with
  | nil => simp only [List.nil_append, prod3, one_mul3]
  | cons f L ih => simp only [List.cons_append, prod3, ih, mul_assoc3]

/-- **Factorization into irreducibles**, up to a constant. -/
theorem factorization : ∀ (d : Nat) (f : P3), Deg f d →
    ∃ (L : List P3) (u : P3), (∀ g, g ∈ L → Irr g) ∧ Deg u 0 ∧ f = u * prod3 L := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro f hf
    by_cases hd : d = 0
    · subst hd
      exact ⟨[], f, (fun g hg => by cases hg), hf, by simp only [prod3]; rw [mul_comm3, one_mul3]⟩
    by_cases hi : Irr f
    · refine ⟨[f], one3, fun g hg => ?_, deg_one, ?_⟩
      · rw [List.mem_singleton.1 hg]; exact hi
      · simp only [prod3]; rw [one_mul3, mul_comm3, one_mul3]
    · have : ∃ a b i j, f = a * b ∧ Deg a i ∧ Deg b j ∧ i ≠ 0 ∧ j ≠ 0 := by
        apply Classical.byContradiction; intro hno
        apply hi
        refine ⟨⟨d, by omega, hf⟩, fun a b hab i j ha hb => ?_⟩
        apply Classical.byContradiction; intro h
        exact hno ⟨a, b, i, j, hab, ha, hb, fun e => h (Or.inl e), fun e => h (Or.inr e)⟩
      obtain ⟨a, b, i, j, hab, ha, hb, h1, h2⟩ := this
      have hs := deg_unique hf (by rw [hab]; exact deg_mul ha hb)
      obtain ⟨La, ua, hLa, hua, ea⟩ := ih i (by omega) a ha
      obtain ⟨Lb, ub, hLb, hub, eb⟩ := ih j (by omega) b hb
      refine ⟨La ++ Lb, ua * ub, fun g hg => ?_, deg_mul hua hub, ?_⟩
      · rcases List.mem_append.1 hg with h | h
        · exact hLa g h
        · exact hLb g h
      · rw [hab, prod3_append, ea, eb]; ac_rfl

theorem irr_ne {f : P3} (h : Irr f) : f ≠ zero3 := by
  obtain ⟨⟨d, _, hd⟩, _⟩ := h; intro e; rw [e] at hd; exact not_deg_zero _ hd

/-- **Distribution of the factors.** -/
theorem distribute : ∀ (L : List P3), (∀ g, g ∈ L → Irr g) → ∀ a b : P3, Dv (prod3 L) (a * b) →
    ∃ I J : List P3, I.Sublist L ∧ J.Sublist L ∧ prod3 I * prod3 J = prod3 L ∧ Dv (prod3 I) a ∧ Dv (prod3 J) b := by
  intro L; induction L with
  | nil =>
    intro _ a b _
    exact ⟨[], [], List.Sublist.refl _, List.Sublist.refl _, by simp only [prod3, one_mul3],
      ⟨a, by simp only [prod3, one_mul3]⟩, ⟨b, by simp only [prod3, one_mul3]⟩⟩
  | cons g L ih =>
    intro hL a b hab
    have hg := hL g List.mem_cons_self
    have hL' : ∀ x, x ∈ L → Irr x := fun x hx => hL x (List.mem_cons_of_mem _ hx)
    obtain ⟨c, hc⟩ := hab
    simp only [prod3] at hc
    by_cases hb : Dv g b
    · obtain ⟨b', hb'⟩ := hb
      have : a * b' = prod3 L * c := by
        apply mul_cancel3 (irr_ne hg)
        rw [← mul_assoc3 g (prod3 L), ← hc, hb']; ac_rfl
      obtain ⟨I, J, hI, hJ, hIJ, hIa, ⟨w, hw⟩⟩ := ih hL' a b' ⟨c, this⟩
      refine ⟨I, g :: J, hI.cons _, hJ.cons₂ _, ?_, hIa, ⟨w, ?_⟩⟩
      · simp only [prod3]; rw [← hIJ]; ac_rfl
      · simp only [prod3]; rw [hb', hw]; ac_rfl
    · obtain ⟨k, hk⟩ := a.2.2
      obtain ⟨a', ha'⟩ := irr_prime hg hb k a hk ⟨prod3 L * c, by rw [hc]; ac_rfl⟩
      have : a' * b = prod3 L * c := by
        apply mul_cancel3 (irr_ne hg)
        rw [← mul_assoc3 g (prod3 L), ← hc, ha']; ac_rfl
      obtain ⟨I, J, hI, hJ, hIJ, ⟨w, hw⟩, hJb⟩ := ih hL' a' b ⟨c, this⟩
      refine ⟨g :: I, J, hI.cons₂ _, hJ.cons _, ?_, ⟨w, ?_⟩, hJb⟩
      · simp only [prod3]; rw [← hIJ]; ac_rfl
      · simp only [prod3]; rw [ha', hw]; ac_rfl

end Moments
