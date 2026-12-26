import Moments.Factor
/-!
# A short list containing all sub-products of a factorization

Let `L` be a list of irreducible polynomials whose product has degree `D`. For every `T ≥ 1`
all products of sublists of `L` lie in the list `cands T M L` (`M ≥ D`), which has at most
`(M+1)^(3^T) · 2^(D/T)` members: a factor of degree below `T` is one of `3^T` polynomials,
so only its multiplicity matters, and at most `D/T` factors have degree `T` or more.
-/

namespace Moments
open Classical

theorem length_flatMap_const {α β : Type} (f : α → List β) (k : Nat) (hf : ∀ x, (f x).length = k) :
    ∀ L : List α, (L.flatMap f).length = L.length * k := by
  intro L; induction L with
  | nil => simp
  | cons x L ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, ih, hf, Nat.succ_mul]; omega

/-- All sublists. -/
def subs : List P3 → List (List P3)
  | [] => [[]]
  | f :: L => subs L ++ (subs L).map (fun I => f :: I)

theorem length_subs : ∀ L, (subs L).length = 2 ^ L.length := by
  intro L; induction L with
  | nil => rfl
  | cons f L ih => simp only [subs, List.length_append, List.length_map, ih, List.length_cons, Nat.pow_succ]; omega

theorem mem_subs {I L : List P3} (h : I.Sublist L) : I ∈ subs L := by
  induction h with
  | slnil => exact List.mem_singleton.2 rfl
  | cons a _ ih => exact List.mem_append.2 (Or.inl ih)
  | cons₂ a _ ih => exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨_, ih, rfl⟩))

/-- All polynomials of degree below `T`. -/
def enumP : Nat → List P3
  | 0 => [zero3]
  | T + 1 => (enumP T).flatMap (fun e => [e + mon 0 T, e + mon 1 T, e + mon 2 T])

theorem length_enumP : ∀ T, (enumP T).length = 3 ^ T := by
  intro T; induction T with
  | zero => rfl
  | succ T ih => simp only [enumP]; rw [length_flatMap_const _ 3 (fun _ => rfl), ih, Nat.pow_succ]

theorem mem_enumP : ∀ (T : Nat) (a : P3), (∀ i, T ≤ i → a.1 i = 0) → a ∈ enumP T := by
  intro T; induction T with
  | zero =>
    intro a h
    exact List.mem_singleton.2 (P3.ext' fun i => by rw [h i (by omega), zero_coef])
  | succ T ih =>
    intro a h
    -- remove the top coefficient
    have hb : ∀ i, T ≤ i → (a + -(mon (a.1 T) T)).1 i = 0 := by
      intro i hi
      rw [add_coef, neg_coef, mon_coef]
      by_cases e : i = T
      · rw [if_pos e, e]; omega
      · rw [if_neg e, h i (by omega)]; rfl
    have hm := ih _ hb
    have e : a = (a + -(mon (a.1 T) T)) + mon (a.1 T) T := by
      apply P3.ext'; intro i; simp only [add_coef, neg_coef]; omega
    refine List.mem_flatMap.2 ⟨_, hm, ?_⟩
    generalize a + -(mon (a.1 T) T) = b at e
    rcases a.cases3 T with h | h | h <;> rw [h] at e <;> rw [e] <;> simp

/-- Powers. -/
def pw (a : P3) : Nat → P3
  | 0 => one3
  | k + 1 => a * pw a k

/-- All products `∏_{f ∈ E} f^(k_f)` with exponents `k_f ≤ M`. -/
def prods (M : Nat) : List P3 → List P3
  | [] => [one3]
  | a :: E => (List.range (M + 1)).flatMap (fun k => (prods M E).map (fun q => pw a k * q))

theorem length_prods (M : Nat) : ∀ E, (prods M E).length = (M + 1) ^ E.length := by
  intro E; induction E with
  | nil => rfl
  | cons a E ih =>
    simp only [prods]
    rw [length_flatMap_const _ ((M + 1) ^ E.length) (fun _ => by rw [List.length_map, ih]),
      List.length_range, List.length_cons, Nat.pow_succ, Nat.mul_comm]

theorem prod_filter (p : P3 → Bool) : ∀ I : List P3,
    prod3 I = prod3 (I.filter p) * prod3 (I.filter (fun x => !p x)) := by
  intro I; induction I with
  | nil => simp only [List.filter_nil, prod3, one_mul3]
  | cons f I ih =>
    cases h : p f
    · rw [List.filter_cons_of_neg (by simp [h]), List.filter_cons_of_pos (by simp [h])]
      simp only [prod3]; rw [ih]; ac_rfl
    · rw [List.filter_cons_of_pos h, List.filter_cons_of_neg (by simp [h])]
      simp only [prod3]; rw [ih]; ac_rfl

theorem prod_const (a : P3) : ∀ I : List P3, (∀ g, g ∈ I → g = a) → prod3 I = pw a I.length := by
  intro I; induction I with
  | nil => intro _; rfl
  | cons f I ih =>
    intro h
    simp only [prod3, List.length_cons, pw]
    rw [h f List.mem_cons_self, ih (fun g hg => h g (List.mem_cons_of_mem _ hg))]

theorem mem_prods (M : Nat) : ∀ (E I : List P3), (∀ g, g ∈ I → g ∈ E) → I.length ≤ M → prod3 I ∈ prods M E := by
  intro E; induction E with
  | nil =>
    intro I h _
    cases I with
    | nil => exact List.mem_singleton.2 rfl
    | cons f I => exact absurd (h f List.mem_cons_self) (by simp)
  | cons a E ih =>
    intro I h hl
    rw [prod_filter (fun x => decide (x = a)) I]
    have h1 := List.length_filter_le (fun x => decide (x = a)) I
    have h2 := List.length_filter_le (fun x => !decide (x = a)) I
    rw [prod_const a (I.filter (fun x => decide (x = a))) (fun g hg => by
      simpa using (List.mem_filter.1 hg).2)]
    refine List.mem_flatMap.2 ⟨_, List.mem_range.2 (by omega), List.mem_map.2 ⟨_, ih _ (fun g hg => ?_) (by omega), rfl⟩⟩
    obtain ⟨g1, g2⟩ := List.mem_filter.1 hg
    rcases List.mem_cons.1 (h g g1) with e | e
    · simp [e] at g2
    · exact e

/-- Degree below `T`. -/
noncomputable def small (T : Nat) (g : P3) : Bool := decide (∀ i, T ≤ i → g.1 i = 0)

/-- The candidates for sub-products of `L`. -/
noncomputable def cands (T M : Nat) (L : List P3) : List P3 :=
  (prods M (enumP T)).flatMap (fun s => (subs (L.filter (fun x => !small T x))).map (fun J => s * prod3 J))

theorem length_cands (T M : Nat) (L : List P3) :
    (cands T M L).length = (M + 1) ^ 3 ^ T * 2 ^ (L.filter (fun x => !small T x)).length := by
  unfold cands
  rw [length_flatMap_const _ _ (fun _ => by rw [List.length_map, length_subs]), length_prods, length_enumP]

theorem mem_cands (T M : Nat) {I L : List P3} (h : I.Sublist L) (hM : L.length ≤ M) : prod3 I ∈ cands T M L := by
  rw [prod_filter (small T) I]
  have h1 := List.length_filter_le (small T) I
  have h2 := h.length_le
  refine List.mem_flatMap.2 ⟨_, mem_prods M (enumP T) _ (fun g hg => ?_) (by omega),
    List.mem_map.2 ⟨_, mem_subs (h.filter _), rfl⟩⟩
  exact mem_enumP T g (by simpa [small] using (List.mem_filter.1 hg).2)

theorem deg_prod_ge (t : Nat) : ∀ L : List P3, (∀ g, g ∈ L → ∃ d, t ≤ d ∧ Deg g d) →
    ∃ D, Deg (prod3 L) D ∧ t * L.length ≤ D := by
  intro L; induction L with
  | nil => intro _; exact ⟨0, deg_one, by simp⟩
  | cons g L ih =>
    intro h
    obtain ⟨d, hd, hg⟩ := h g List.mem_cons_self
    obtain ⟨D, hD, hl⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨d + D, deg_mul hg hD, by rw [List.length_cons, Nat.mul_succ]; omega⟩

theorem length_le_deg {L : List P3} (hL : ∀ g, g ∈ L → Irr g) {D : Nat} (hD : Deg (prod3 L) D) : L.length ≤ D := by
  obtain ⟨D', h1, h2⟩ := deg_prod_ge 1 L (fun g hg => (hL g hg).1)
  rw [deg_unique hD h1]; omega

/-- At most `D/T` factors have degree `T` or more. -/
theorem length_big (T : Nat) {L : List P3} (hL : ∀ g, g ∈ L → Irr g) {D : Nat} (hD : Deg (prod3 L) D) :
    T * (L.filter (fun x => !small T x)).length ≤ D := by
  obtain ⟨D1, h1, h2⟩ := deg_prod_ge T (L.filter (fun x => !small T x)) (fun g hg => by
    obtain ⟨g1, g2⟩ := List.mem_filter.1 hg
    obtain ⟨d, _, hd⟩ := (hL g g1).1
    refine ⟨d, ?_, hd⟩
    apply Classical.byContradiction; intro hlt
    have : small T g = true := by
      unfold small; exact decide_eq_true (fun i hi => hd.2 i (by omega))
    simp [this] at g2)
  obtain ⟨D0, h3, _⟩ := deg_prod_ge 0 (L.filter (small T)) (fun g hg => by
    obtain ⟨d, _, hd⟩ := (hL g (List.mem_filter.1 hg).1).1
    exact ⟨d, by omega, hd⟩)
  have := deg_unique hD (by rw [prod_filter (small T) L]; exact deg_mul h3 h1)
  omega

end Moments
