/-!
# Weighted sums over ternary vectors

`tmass ω k F` is the sum of `F u · ω(u₀) ⋯ ω(u_{k-1})` over all lists `u ∈ {-1,0,1}^k`;
the head `u₀` is summed outermost, so later coordinates are summed inside earlier ones.
-/

namespace Moments

/-- `tri G = G (-1) + G 0 + G 1`. -/
def tri (G : Int → Nat) : Nat := G (-1) + G 0 + G 1

/-- Weighted sum over `{-1,0,1}^k`. -/
def tmass (ω : Int → Nat) : Nat → (List Int → Nat) → Nat
  | 0, F => F []
  | k + 1, F => tri (fun t => ω t * tmass ω k (fun l => F (t :: l)))

/-- Ternary lists of length `k`. -/
def Tern (k : Nat) (l : List Int) : Prop :=
  l.length = k ∧ ∀ x ∈ l, x = -1 ∨ x = 0 ∨ x = 1

theorem tern_cons {k : Nat} {t : Int} {l : List Int} (ht : t = -1 ∨ t = 0 ∨ t = 1) (hl : Tern k l) :
    Tern (k + 1) (t :: l) := by
  refine ⟨by simp [hl.1], ?_⟩
  intro x hx; simp at hx; rcases hx with rfl | hx; exact ht; exact hl.2 x hx

theorem tmass_congr (ω : Int → Nat) : ∀ (k : Nat) (F G : List Int → Nat),
    (∀ l, Tern k l → F l = G l) → tmass ω k F = tmass ω k G := by
  intro k; induction k with
  | zero => intro F G h; exact h [] ⟨rfl, by simp⟩
  | succ k ih =>
    intro F G h
    simp only [tmass, tri]
    rw [ih (fun l => F ((-1) :: l)) (fun l => G ((-1) :: l)) (fun l hl => h _ (tern_cons (by omega) hl)),
      ih (fun l => F (0 :: l)) (fun l => G (0 :: l)) (fun l hl => h _ (tern_cons (by omega) hl)),
      ih (fun l => F (1 :: l)) (fun l => G (1 :: l)) (fun l hl => h _ (tern_cons (by omega) hl))]

theorem tmass_mono (ω : Int → Nat) : ∀ (k : Nat) (F G : List Int → Nat),
    (∀ l, Tern k l → F l ≤ G l) → tmass ω k F ≤ tmass ω k G := by
  intro k; induction k with
  | zero => intro F G h; exact h [] ⟨rfl, by simp⟩
  | succ k ih =>
    intro F G h
    simp only [tmass, tri]
    have h1 := ih (fun l => F ((-1) :: l)) (fun l => G ((-1) :: l)) (fun l hl => h _ (tern_cons (by omega) hl))
    have h2 := ih (fun l => F (0 :: l)) (fun l => G (0 :: l)) (fun l hl => h _ (tern_cons (by omega) hl))
    have h3 := ih (fun l => F (1 :: l)) (fun l => G (1 :: l)) (fun l hl => h _ (tern_cons (by omega) hl))
    have := Nat.mul_le_mul_left (ω (-1)) h1
    have := Nat.mul_le_mul_left (ω 0) h2
    have := Nat.mul_le_mul_left (ω 1) h3
    omega

theorem tmass_add (ω : Int → Nat) : ∀ (k : Nat) (F G : List Int → Nat),
    tmass ω k (fun l => F l + G l) = tmass ω k F + tmass ω k G := by
  intro k; induction k with
  | zero => intro F G; rfl
  | succ k ih =>
    intro F G
    simp only [tmass, tri]
    rw [ih, ih, ih]; simp only [Nat.mul_add]; omega

theorem tmass_mul_left (ω : Int → Nat) (C : Nat) : ∀ (k : Nat) (F : List Int → Nat),
    tmass ω k (fun l => C * F l) = C * tmass ω k F := by
  intro k; induction k with
  | zero => intro F; rfl
  | succ k ih =>
    intro F
    simp only [tmass, tri]
    rw [ih, ih, ih]; simp only [Nat.mul_add, Nat.mul_left_comm]

theorem tmass_const (ω : Int → Nat) (C : Nat) : ∀ k : Nat,
    tmass ω k (fun _ => C) = tri ω ^ k * C := by
  intro k; induction k with
  | zero => simp [tmass]
  | succ k ih =>
    simp only [tmass, tri, ih, Nat.pow_succ]
    simp only [tri, Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem tmass_zero (ω : Int → Nat) (k : Nat) : tmass ω k (fun _ => 0) = 0 := by
  have := tmass_const ω 0 k; simpa using this

/-- Fubini: split the coordinates into the first `s` and the remaining `k`. -/
theorem tmass_split (ω : Int → Nat) : ∀ (s k : Nat) (F : List Int → Nat),
    tmass ω (s + k) F = tmass ω s (fun p => tmass ω k (fun t => F (p ++ t))) := by
  intro s; induction s with
  | zero => intro k F; simp [tmass]
  | succ s ih =>
    intro k F
    have e : s + 1 + k = (s + k) + 1 := by omega
    rw [e]; simp only [tmass, tri, ih]; rfl

/-- Exchange of two weighted sums. -/
theorem tmass_comm (ω ω' : Int → Nat) : ∀ (j k : Nat) (F : List Int → List Int → Nat),
    tmass ω j (fun p => tmass ω' k (fun q => F p q))
      = tmass ω' k (fun q => tmass ω j (fun p => F p q)) := by
  intro j; induction j with
  | zero => intro k F; rfl
  | succ j ih =>
    intro k F
    simp only [tmass, tri]
    rw [ih, ih, ih, ← tmass_mul_left, ← tmass_mul_left, ← tmass_mul_left, ← tmass_add, ← tmass_add]

theorem tmass_le_of_le_one (ω : Int → Nat) (B : Nat) (hB : ∀ t, ω t ≤ B) :
    ∀ (k : Nat) (F : List Int → Nat),
    (∀ l, Tern k l → F l ≤ 1) →
    (∀ l l', Tern k l → Tern k l' → F l ≠ 0 → F l' ≠ 0 → l = l') →
    tmass ω k F ≤ B ^ k := by
  intro k; induction k with
  | zero => intro F h1 _; simpa [tmass] using h1 [] ⟨rfl, by simp⟩
  | succ k ih =>
    intro F h1 huniq
    simp only [tmass, tri]
    -- at most one head value carries mass
    have sub : ∀ t, (t = -1 ∨ t = 0 ∨ t = 1) →
        tmass ω k (fun l => F (t :: l)) ≤ B ^ k :=
      fun t ht => ih _ (fun l hl => h1 _ (tern_cons ht hl))
        (fun l l' hl hl' a b => by
          have := huniq _ _ (tern_cons ht hl) (tern_cons ht hl') a b
          simpa using this)
    have zero_of : ∀ t t', (t = -1 ∨ t = 0 ∨ t = 1) → (t' = -1 ∨ t' = 0 ∨ t' = 1) → t ≠ t' →
        tmass ω k (fun l => F (t :: l)) ≠ 0 → tmass ω k (fun l => F (t' :: l)) = 0 := by
      intro t t' ht ht' hne hnz
      apply Classical.byContradiction; intro hnz'
      -- find supporting lists
      have ex : ∀ s, (s = -1 ∨ s = 0 ∨ s = 1) → tmass ω k (fun l => F (s :: l)) ≠ 0 →
          ∃ l, Tern k l ∧ F (s :: l) ≠ 0 := by
        intro s _ hs
        apply Classical.byContradiction; intro hno
        apply hs
        rw [tmass_congr ω k _ (fun _ => 0) (fun l hl => by
          apply Classical.byContradiction; intro h; exact hno ⟨l, hl, h⟩)]
        exact tmass_zero ω k
      obtain ⟨l, hl, hF⟩ := ex t ht hnz
      obtain ⟨l', hl', hF'⟩ := ex t' ht' hnz'
      have := huniq _ _ (tern_cons ht hl) (tern_cons ht' hl') hF hF'
      simp at this; exact hne this.1
    have hm1 := hB (-1); have h0 := hB 0; have hp1 := hB 1
    have s1 := sub (-1) (by omega); have s0 := sub 0 (by omega); have sp := sub 1 (by omega)
    have k1 := Nat.mul_le_mul hm1 s1; have k0 := Nat.mul_le_mul h0 s0; have kp := Nat.mul_le_mul hp1 sp
    rw [Nat.pow_succ, Nat.mul_comm (B ^ k) B]
    by_cases a : tmass ω k (fun l => F ((-1) :: l)) = 0
    · by_cases b : tmass ω k (fun l => F (0 :: l)) = 0
      · rw [a, b]; simp; exact kp
      · have := zero_of 0 1 (by omega) (by omega) (by decide) b
        rw [a, this]; simp; exact k0
    · have e0 := zero_of (-1) 0 (by omega) (by omega) (by decide) a
      have e1 := zero_of (-1) 1 (by omega) (by omega) (by decide) a
      rw [e0, e1]; simp; exact k1

end Moments
