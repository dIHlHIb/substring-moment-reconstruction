/-! Finite sums of integer sequences over `0, …, n-1`, with the few lemmas used later. -/

namespace Moments

/-- `sumTo f n = f 0 + f 1 + ⋯ + f (n-1)`. -/
def sumTo (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumTo f n + f n

@[simp] theorem sumTo_zero (f : Nat → Int) : sumTo f 0 = 0 := rfl
@[simp] theorem sumTo_succ (f : Nat → Int) (n : Nat) : sumTo f (n+1) = sumTo f n + f n := rfl

theorem sumTo_congr {f g : Nat → Int} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo_succ]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumTo_add (f g : Nat → Int) (n : Nat) :
    sumTo (fun i => f i + g i) n = sumTo f n + sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo_succ, ih]; omega

theorem sumTo_sub (f g : Nat → Int) (n : Nat) :
    sumTo (fun i => f i - g i) n = sumTo f n - sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo_succ, ih]; omega

theorem sumTo_neg (f : Nat → Int) (n : Nat) :
    sumTo (fun i => - f i) n = - sumTo f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo_succ, ih]; omega

theorem sumTo_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    sumTo (fun i => c * f i) n = c * sumTo f n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sumTo_succ, ih, Int.mul_add]

theorem sumTo_const_zero (n : Nat) : sumTo (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

theorem sumTo_eq_zero {f : Nat → Int} {n : Nat} (h : ∀ i, i < n → f i = 0) : sumTo f n = 0 := by
  rw [sumTo_congr h, sumTo_const_zero]

/-- Peel off the first term. -/
theorem sumTo_succ' (f : Nat → Int) (n : Nat) :
    sumTo f (n+1) = f 0 + sumTo (fun i => f (i+1)) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sumTo_succ, ih, sumTo_succ]; omega

theorem sumTo_split (f : Nat → Int) (a b : Nat) :
    sumTo f (a + b) = sumTo f a + sumTo (fun i => f (a + i)) b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, sumTo_succ, ih, sumTo_succ]; omega

/-- Reversal of the order of summation. -/
theorem sumTo_rev (f : Nat → Int) (n : Nat) :
    sumTo (fun i => f (n - 1 - i)) n = sumTo f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ', sumTo_succ]
    have : sumTo (fun i => f (n + 1 - 1 - (i + 1))) n = sumTo (fun i => f (n - 1 - i)) n :=
      sumTo_congr (fun i _ => by congr 1; omega)
    rw [this, ih]; simp only [Nat.add_sub_cancel, Nat.sub_zero]; omega

/-- Exchange of a double sum. -/
theorem sumTo_comm (f : Nat → Nat → Int) (m n : Nat) :
    sumTo (fun i => sumTo (fun j => f i j) n) m = sumTo (fun j => sumTo (fun i => f i j) m) n := by
  induction m with
  | zero => simp [sumTo_const_zero]
  | succ m ih => rw [sumTo_succ, ih, ← sumTo_add]; rfl

/-- Changing one value of the summand. -/
theorem sumTo_update (f : Nat → Int) (j : Nat) (c : Int) (n : Nat) (hj : j < n) :
    sumTo (fun i => if i = j then c else f i) n = sumTo f n - f j + c := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumTo_succ]
    by_cases h : j < n
    · rw [ih h]; have : n ≠ j := by omega
      simp [this]; omega
    · have hjn : j = n := by omega
      subst hjn
      have : sumTo (fun i => if i = j then c else f i) j = sumTo f j :=
        sumTo_congr (fun i hi => by
          have : i ≠ j := (by omega)
          simp [this])
      rw [this]; simp

/-- A sum is unchanged under an involution of the index range. -/
theorem sumTo_involution (f : Nat → Int) : ∀ (n : Nat) (φ : Nat → Nat),
    (∀ i, i < n → φ i < n) → (∀ i, i < n → φ (φ i) = i) →
    sumTo (fun i => f (φ i)) n = sumTo f n := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro φ hlt hinv
    by_cases hfix : φ n = n
    · have hlt' : ∀ i, i < n → φ i < n := by
        intro i hi
        have h1 := hlt i (by omega)
        by_cases heq : φ i = n
        · have := hinv i (by omega); rw [heq, hfix] at this; omega
        · omega
      rw [sumTo_succ, sumTo_succ, ih φ hlt' (fun i hi => hinv i (by omega)), hfix]
    · have hj : φ n < n := by have := hlt n (by omega); omega
      let j := φ n
      have hφj : φ j = n := hinv n (by omega)
      let ψ : Nat → Nat := fun i => if i = j then j else φ i
      have hlt' : ∀ i, i < n → ψ i < n := by
        intro i hi
        by_cases hij : i = j
        · simp [ψ, hij]; exact hj
        · simp only [ψ, hij, if_false]
          have h1 := hlt i (by omega)
          by_cases heq : φ i = n
          · have := hinv i (by omega); rw [heq] at this; exact absurd this.symm hij
          · omega
      have hinv' : ∀ i, i < n → ψ (ψ i) = i := by
        intro i hi
        by_cases hij : i = j
        · simp [ψ, hij]
        · have hne : φ i ≠ j := by
            intro h; have := hinv i (by omega); rw [h, hφj] at this; omega
          simp only [ψ, hij, hne, if_false]; exact hinv i (by omega)
      have key := ih ψ hlt' hinv'
      have hupd : sumTo (fun i => f (ψ i)) n
          = sumTo (fun i => f (φ i)) n - f (φ j) + f j := by
        rw [← sumTo_update (fun i => f (φ i)) j (f j) n hj]
        apply sumTo_congr; intro i _
        by_cases hij : i = j
        · simp [ψ, hij]
        · simp [ψ, hij]
      rw [sumTo_succ, sumTo_succ]
      rw [hupd, hφj] at key
      show sumTo (fun i => f (φ i)) n + f j = sumTo f n + f n
      omega

end Moments
