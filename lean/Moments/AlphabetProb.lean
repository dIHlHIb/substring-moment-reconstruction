import Moments.Family
import Moments.Alphabet
/-!
# Fixed alphabets: the probability bound

Letters of `Fin a` are drawn independently, letter `e` with weight `w e ≥ 1` (probability
`w e / Σ w`). The indicator word of a set `{c, d}` is then a Bernoulli word with weights
`Σ_{e ∈ S} w e` and `Σ_{e ∉ S} w e` (`amass_pairInd`). A union bound over all pairs with
Theorem 1 gives the alphabet statement of the paper.
-/

namespace Moments
open Classical

/-- The word `e z e'` over `Fin a`. -/
def awrap {a n : Nat} (e : Fin a) (z : AWord a n) (e' : Fin a) : AWord a (n + 2) := fun i =>
  if h0 : i.val = 0 then e else if h1 : i.val = n + 1 then e' else z ⟨i.val - 1, by omega⟩

/-- Weighted sum over all words of length `n` over `Fin a`: the word `x` has weight
`∏_i w (x_i)`. Same recursion as `wmass` (outer pair first). -/
def amass {a : Nat} (w : Fin a → Nat) : (n : Nat) → (AWord a n → Nat) → Nat
  | 0, F => F (fun i => i.elim0)
  | 1, F => ((List.finRange a).map (fun e => w e * F (fun _ => e))).sum
  | n + 2, F => ((List.finRange a).map (fun e => ((List.finRange a).map (fun e' =>
      w e * w e' * amass w n (fun z => F (awrap e z e')))).sum)).sum

/-- Membership of a letter in `{c, d}`. -/
def memb {a : Nat} (c d e : Fin a) : Bool := decide (e = c) || decide (e = d)

theorem mem_finRange' {a : Nat} (i : Fin a) : i ∈ List.finRange a :=
  List.mem_iff_getElem.2 ⟨i.val, by simp, by simp⟩

theorem sum_map_add {α : Type} (L : List α) (f g : α → Nat) :
    (L.map (fun e => f e + g e)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_zero {α : Type} (L : List α) : (L.map (fun _ => (0 : Nat))).sum = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih]

theorem sum_map_mono {α : Type} (L : List α) (f g : α → Nat) (h : ∀ e, f e ≤ g e) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons x L ih => simp only [List.map_cons, List.sum_cons]; have := h x; omega

theorem split_sum {α : Type} (L : List α) (p : α → Bool) (w : α → Nat) (G : Bool → Nat) :
    (L.map (fun e => w e * G (p e))).sum
      = (L.map (fun e => if p e then w e else 0)).sum * G true
        + (L.map (fun e => if p e then 0 else w e)).sum * G false := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    cases h : p x <;> simp only [if_true, if_false, Bool.false_eq_true] <;>
      simp only [Nat.add_mul, Nat.zero_add, Nat.zero_mul] <;> omega

theorem pairInd_awrap {a n : Nat} (c d e e' : Fin a) (z : AWord a n) :
    pairInd c d (awrap e z e') = wrap (memb c d e) (pairInd c d z) (memb c d e') := by
  funext i
  unfold pairInd awrap wrap memb
  by_cases h0 : i.val = 0
  · simp [h0]
  · by_cases h1 : i.val = n + 1
    · simp [h1]
    · simp [h0, h1]

/-- **Push-forward to an indicator word.** -/
theorem amass_pairInd {a : Nat} (w : Fin a → Nat) (c d : Fin a) : ∀ (n : Nat) (G : Word n → Nat),
    amass w n (fun x => G (pairInd c d x))
      = wmass ((List.finRange a).map (fun e => if memb c d e then w e else 0)).sum
          ((List.finRange a).map (fun e => if memb c d e then 0 else w e)).sum n G := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro G
    generalize hS : ((List.finRange a).map (fun e => if memb c d e then w e else 0)).sum = S
    generalize hT : ((List.finRange a).map (fun e => if memb c d e then 0 else w e)).sum = T
    match n with
    | 0 =>
      simp only [amass, wmass]; congr 1; funext i; exact i.elim0
    | 1 =>
      simp only [amass, wmass]
      have := split_sum (List.finRange a) (memb c d) w (fun b => G (fun _ => b))
      rw [hS, hT] at this
      exact this
    | n + 2 =>
      simp only [amass, wmass, bw, if_true, if_false, Bool.false_eq_true]
      have inner : ∀ e, ((List.finRange a).map (fun e' =>
          w e * w e' * amass w n (fun z => G (pairInd c d (awrap e z e'))))).sum
          = w e * (S * wmass S T n (fun z => G (wrap (memb c d e) z true))
              + T * wmass S T n (fun z => G (wrap (memb c d e) z false))) := by
        intro e
        have h1 : (fun e' => w e * w e' * amass w n (fun z => G (pairInd c d (awrap e z e'))))
            = (fun e' => w e' * (fun b' => w e * wmass S T n (fun z => G (wrap (memb c d e) z b'))) (memb c d e')) := by
          funext e'
          simp only [pairInd_awrap]
          rw [← hS, ← hT, ih n (by omega) (fun z' => G (wrap (memb c d e) z' (memb c d e')))]
          rw [Nat.mul_comm (w e) (w e'), Nat.mul_assoc]
        have sp := split_sum (List.finRange a) (memb c d) w
          (fun b' => w e * wmass S T n (fun z => G (wrap (memb c d e) z b')))
        rw [h1, sp, hS, hT]
        simp only [Nat.mul_add]; rw [Nat.mul_left_comm S, Nat.mul_left_comm T]
      simp only [inner]
      have outer := split_sum (List.finRange a) (memb c d) w
        (fun b => S * wmass S T n (fun z => G (wrap b z true)) + T * wmass S T n (fun z => G (wrap b z false)))
      rw [hS, hT] at outer
      rw [outer]
      simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem amass_add {a : Nat} (w : Fin a → Nat) : ∀ (n : Nat) (F G : AWord a n → Nat),
    amass w n (fun x => F x + G x) = amass w n F + amass w n G := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro F G
    match n with
    | 0 => rfl
    | 1 => simp only [amass, Nat.mul_add]; rw [sum_map_add]
    | n + 2 =>
      simp only [amass]
      rw [← sum_map_add]; congr 1; apply List.map_congr_left; intro e _
      rw [← sum_map_add]; congr 1; apply List.map_congr_left; intro e' _
      have := ih n (by omega) (fun z => F (awrap e z e')) (fun z => G (awrap e z e'))
      simp only at this; rw [this, Nat.mul_add]

theorem amass_zero {a : Nat} (w : Fin a → Nat) : ∀ n : Nat, amass w n (fun _ => 0) = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    match n with
    | 0 => rfl
    | 1 => simp only [amass, Nat.mul_zero]; exact sum_map_zero _
    | n + 2 =>
      simp only [amass, ih n (by omega), Nat.mul_zero]
      rw [sum_map_zero]; exact sum_map_zero _

theorem amass_mono {a : Nat} (w : Fin a → Nat) : ∀ (n : Nat) (F G : AWord a n → Nat),
    (∀ x, F x ≤ G x) → amass w n F ≤ amass w n G := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro F G h
    match n with
    | 0 => exact h _
    | 1 => exact sum_map_mono _ _ _ (fun e => Nat.mul_le_mul_left _ (h _))
    | n + 2 =>
      apply sum_map_mono; intro e; apply sum_map_mono; intro e'
      exact Nat.mul_le_mul_left _ (ih n (by omega) _ _ (fun z => h _))

theorem amass_lsum {a : Nat} (w : Fin a → Nat) (n : Nat) {β : Type} (F : β → AWord a n → Nat) :
    ∀ L : List β, amass w n (fun x => (L.map (fun P => F P x)).sum) = (L.map (fun P => amass w n (F P))).sum := by
  intro L; induction L with
  | nil => exact amass_zero w n
  | cons P L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [amass_add, ih]

/-! ## The constant word is never ambiguous -/

theorem sumTo_le_one {f : Nat → Int} : ∀ n, (∀ i, i < n → f i ≤ 1) → sumTo f n ≤ n := by
  intro n; induction n with
  | zero => intro _; simp
  | succ n ih => intro h; rw [sumTo_succ]; have := ih (fun i hi => h i (by omega)); have := h n (by omega); omega

theorem all_one {f : Nat → Int} : ∀ n, (∀ i, i < n → f i ≤ 1) → sumTo f n = n → ∀ i, i < n → f i = 1 := by
  intro n; induction n with
  | zero => intro _ _ i hi; omega
  | succ n ih =>
    intro h hs i hi
    rw [sumTo_succ] at hs
    have a1 := sumTo_le_one n (fun i hi => h i (by omega))
    have a2 := h n (by omega)
    by_cases hin : i = n
    · subst hin; omega
    · exact ih (fun j hj => h j (by omega)) (by omega) i (by omega)

theorem allTrue_unambiguous (n : Nat) : ¬ AmbiguousMoments (fun _ : Fin n => true) := by
  rintro ⟨y, hxy, h1, _⟩
  apply h1
  apply (word_ext _).symm
  intro j hj
  have hb : bit (fun _ : Fin n => true) j = 1 := by unfold bit; simp [hj]
  rw [hb]
  have hA := (hxy 1 (by omega) (by omega)).1
  have e1 : ∀ {m : Nat} (z : Word m), momA z 1 = sumTo (bit z) m := by
    intro m z; unfold momA; rw [show m + 1 - 1 = m by omega]
    apply sumTo_congr; intro i _; simp [win]
  rw [e1, e1] at hA
  have hx : sumTo (bit (fun _ : Fin n => true)) n = n := by
    have : ∀ k, k ≤ n → sumTo (bit (fun _ : Fin n => true)) k = k := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih => intro hk; rw [sumTo_succ, ih (by omega)]; unfold bit; simp [show k < n by omega]
    exact this n (Nat.le_refl _)
  rw [hx] at hA
  exact (all_one n (fun i _ => bit_le_one y i) hA.symm j hj).symm

theorem wmass_c_zero (a0 : Nat) : ∀ (n : Nat) (F : Word n → Nat),
    wmass a0 0 n F = a0 ^ n * F (fun _ => true) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro F
    match n with
    | 0 => simp only [wmass, Nat.pow_zero, Nat.one_mul]; congr 1; funext i; exact i.elim0
    | 1 => simp [wmass]
    | n + 2 =>
      simp only [wmass, bw, if_true, if_false, Bool.false_eq_true, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
      rw [ih n (by omega)]
      have : wrap true (fun _ : Fin n => true) true = (fun _ => true) := by
        funext i; unfold wrap; split
        · rfl
        · split <;> rfl
      simp only [this, Nat.pow_succ]; ac_rfl

/-! ## The alphabet statement -/

/-- Some word over `Fin a` outside `{x, x^R}` has the same two moments, at every length, for the
indicator word of every singleton and every pair of letters. -/
def AmbiguousJoint {a n : Nat} (x : AWord a n) : Prop :=
  ∃ y : AWord a n, JointSame x y ∧ y ≠ x ∧ y ≠ arev x

/-- All ordered pairs of letters. -/
def allPairs (a : Nat) : List (Fin a × Fin a) :=
  (List.finRange a).flatMap (fun c => (List.finRange a).map (fun d => (c, d)))

theorem sum_map_const {α : Type} (k : Nat) : ∀ L : List α, (L.map (fun _ => k)).sum = L.length * k := by
  intro L; induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega

theorem allPairs_length (a : Nat) : (allPairs a).length = a * a := by
  unfold allPairs; rw [List.length_flatMap]
  simp only [List.length_map, List.length_finRange]
  rw [sum_map_const, List.length_finRange]

theorem mem_allPairs {a : Nat} (c d : Fin a) : (c, d) ∈ allPairs a :=
  List.mem_flatMap.2 ⟨c, mem_finRange' c, List.mem_map.2 ⟨d, mem_finRange' d, rfl⟩⟩

/-- A positive partial sum contains the full weight of some letter. -/
private theorem partial_sum_ratio {a K : Nat} {w f : Fin a → Nat}
    (h : ∀ i, ((List.finRange a).map w).sum ≤ K * w i)
    (pick : ∀ i, f i = 0 ∨ f i = w i) (pos : 0 < ((List.finRange a).map f).sum) :
    ((List.finRange a).map w).sum ≤ K * ((List.finRange a).map f).sum := by
  by_cases ex : ∃ i, f i ≠ 0
  · obtain ⟨i,hi⟩ := ex
    have g := le_lsum f (List.finRange a) i (mem_finRange' _)
    rw [(pick i).resolve_left hi] at g
    exact Nat.le_trans (h i) (Nat.mul_le_mul_left _ g)
  · have z : f = fun _ => 0 := funext fun i =>
      Classical.byContradiction fun ne => ex ⟨i,ne⟩
    rw [z,sum_map_const,Nat.mul_zero] at pos
    omega

/-- Uniformly in all weights with total at most K times each letter weight. -/
theorem alphabet_uniform (a K : Nat) (hK : 1 ≤ K) :
    ∃ b1 b2 : Nat, b1 < b2 ∧ ∃ n0, ∀ n, n0 ≤ n → ∀ w : Fin a → Nat,
      (∀ i, 1 ≤ w i) → (∀ i, ((List.finRange a).map w).sum ≤ K * w i) →
      b2 ^ (n / 2) * amass w n (fun x => ind (AmbiguousJoint x))
        ≤ a * a * (b1 ^ (n / 2) * ((List.finRange a).map w).sum ^ n) := by
  obtain ⟨b1, b2, hb, n0, h⟩ := theorem1 K hK
  refine ⟨b1, b2, hb, n0, fun n hn w hw ratio => ?_⟩
  generalize hW : ((List.finRange a).map w).sum = W
  have hu : ∀ x : AWord a n, ind (AmbiguousJoint x)
      ≤ ((allPairs a).map (fun P => ind (AmbiguousMoments (pairInd P.1 P.2 x)))).sum := by
    intro x
    by_cases hx : AmbiguousJoint x
    · obtain ⟨y, hxy, h1, h2⟩ := hx
      have : ∃ c d : Fin a, AmbiguousMoments (pairInd c d x) := by
        apply Classical.byContradiction; intro hno
        have hall : ∀ c d : Fin a, ¬ AmbiguousMoments (pairInd c d x) := fun c d hcd => hno ⟨c, d, hcd⟩
        rcases alphabet_orientation x y hall hxy with h | h
        · exact h1 h
        · exact h2 h
      obtain ⟨c, d, hcd⟩ := this
      have := le_lsum (fun P : Fin a × Fin a => ind (AmbiguousMoments (pairInd P.1 P.2 x)))
        (allPairs a) (c, d) (mem_allPairs c d)
      simp only [ind, hcd, if_true] at this
      simp only [ind, show AmbiguousJoint x from ⟨y, hxy, h1, h2⟩, if_true]; exact this
    · simp only [ind, hx, if_false]; exact Nat.zero_le _
  have s1 := amass_mono w n _ _ hu
  rw [amass_lsum] at s1
  have each : ∀ P ∈ allPairs a,
      b2 ^ (n / 2) * amass w n (fun x => ind (AmbiguousMoments (pairInd P.1 P.2 x))) ≤ b1 ^ (n / 2) * W ^ n := by
    intro P _
    rw [amass_pairInd w P.1 P.2 n (fun z => ind (AmbiguousMoments z))]
    have hST : ((List.finRange a).map (fun e => if memb P.1 P.2 e then w e else 0)).sum
        + ((List.finRange a).map (fun e => if memb P.1 P.2 e then 0 else w e)).sum = W := by
      rw [← sum_map_add, ← hW]; congr 1; apply List.map_congr_left; intro e _; split <;> omega
    have hS1 : 1 ≤ ((List.finRange a).map (fun e => if memb P.1 P.2 e then w e else 0)).sum := by
      have := le_lsum (fun e => if memb P.1 P.2 e then w e else 0) (List.finRange a) P.1 (mem_finRange' _)
      have hm : memb P.1 P.2 P.1 = true := by simp [memb]
      simp only [hm, if_true] at this; have := hw P.1; omega
    have rs := partial_sum_ratio ratio
      (f:= fun e => if memb P.1 P.2 e then w e else 0)
      (by intro i; dsimp only; split <;> simp) hS1
    have rt := partial_sum_ratio ratio
      (f:= fun e => if memb P.1 P.2 e then 0 else w e)
      (by intro i; dsimp only; split <;> simp)
    rw [hW] at rs rt
    generalize ((List.finRange a).map (fun e => if memb P.1 P.2 e then w e else 0)).sum = S at hST hS1 rs
    generalize ((List.finRange a).map (fun e => if memb P.1 P.2 e then 0 else w e)).sum = T at hST rt
    by_cases hT0 : T = 0
    · rw [hT0, wmass_c_zero]
      simp only [ind, if_neg (allTrue_unambiguous n), Nat.mul_zero]; exact Nat.zero_le _
    · have hS : S ≤ K*T := Nat.le_trans (by omega : S ≤ W) (rt (by omega))
      have hT : T ≤ K*S := Nat.le_trans (by omega : T ≤ W) rs
      have := h n hn S T hS1 (by omega) hS hT
      rw [hST] at this; exact this
  have := lsum_le _ (b2 ^ (n / 2)) (b1 ^ (n / 2) * W ^ n) (allPairs a) each
  rw [allPairs_length] at this
  exact Nat.le_trans (Nat.mul_le_mul_left _ s1) this

/-- **Alphabet version of Theorem 1.** Letters are independent, letter
`e` having probability `w e / W` with `W = Σ_e w e` and all `w e ≥ 1`. The probability that some
word outside `{x, x^R}` has the same joint record is at most `a² (b₁/b₂)^⌊n/2⌋` for large `n`. -/
theorem alphabet_theorem1 (a : Nat) (w : Fin a → Nat) (hw : ∀ e, 1 ≤ w e) :
    ∃ b1 b2 : Nat, b1 < b2 ∧ ∃ n0, ∀ n, n0 ≤ n →
      b2 ^ (n / 2) * amass w n (fun x => ind (AmbiguousJoint x))
        ≤ a * a * (b1 ^ (n / 2) * ((List.finRange a).map w).sum ^ n) := by
  let W := ((List.finRange a).map w).sum
  obtain ⟨b1,b2,hb,n0,h⟩ := alphabet_uniform a (W+1) (by omega)
  refine ⟨b1,b2,hb,n0,fun n hn => h n hn w hw (fun i => ?_)⟩
  exact Nat.le_trans (Nat.le_succ W) (Nat.le_mul_of_pos_right _ (hw i))

end Moments
