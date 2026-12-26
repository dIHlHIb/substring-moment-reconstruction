import Moments.AlphabetProb
import Moments.Full
/-!
# The final statements with explicit product weights

`wmass` and `amass` sum over words by a recursion. Here the bounds are restated without them:
the weight of a word is the product of the weights of its letters, and the total weight of any
list of distinct ambiguous words obeys the bound. Taking the list of all ambiguous words
gives the probability of ambiguity times `(a + c)^n`.
-/

namespace Moments
open Classical

/-- `f 0 · f 1 ⋯ f (n-1)`. -/
def prodFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => f 0 * prodFin n (fun i => f i.succ)

/-- Weight of a binary word: a factor `a` for every one and a factor `c` for every zero. -/
def weight (a c : Nat) {n : Nat} (x : Word n) : Nat := prodFin n (fun i => if x i then a else c)

/-- Weight of a word over `Fin k`: the product of the weights of its letters. -/
def aweight {k : Nat} (w : Fin k → Nat) {n : Nat} (x : AWord k n) : Nat := prodFin n (fun i => w (x i))

theorem prodFin_last : ∀ (n : Nat) (f : Fin (n + 1) → Nat),
    prodFin (n + 1) f = prodFin n (fun i => f i.castSucc) * f (Fin.last n) := by
  intro n; induction n with
  | zero => intro f; simp only [prodFin, Nat.mul_one, Nat.one_mul]; rfl
  | succ n ih =>
    intro f
    rw [prodFin, ih, prodFin, Nat.mul_assoc]; rfl

/-- Splitting off the first and the last factor. -/
theorem prodFin_ends (n : Nat) (f : Fin (n + 2) → Nat) :
    prodFin (n + 2) f = f 0 * f (Fin.last (n + 1)) * prodFin n (fun i => f ⟨i.val + 1, by omega⟩) := by
  rw [prodFin, prodFin_last]
  have : (fun i : Fin n => f i.castSucc.succ) = (fun i : Fin n => f ⟨i.val + 1, by omega⟩) := rfl
  rw [this, show (Fin.last n).succ = Fin.last (n + 1) from rfl]; ac_rfl

/-! ## Binary words -/

theorem wmass_add (a c : Nat) : ∀ (n : Nat) (F G : Word n → Nat),
    wmass a c n (fun x => F x + G x) = wmass a c n F + wmass a c n G := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro F G
    match n with
    | 0 => rfl
    | 1 => simp only [wmass, Nat.mul_add]; omega
    | n + 2 =>
      simp only [wmass]
      have e := fun b b' => ih n (by omega) (fun z => F (wrap b z b')) (fun z => G (wrap b z b'))
      simp only at e
      rw [e, e, e, e]; simp only [Nat.mul_add]; omega

theorem wmass_nil (a c n : Nat) : wmass a c n (fun _ => 0) = 0 := by
  have h := wmass_add a c n (fun _ => 0) (fun _ => 0)
  simp only [Nat.add_zero] at h; omega

theorem wmass_lsum (a c n : Nat) (F : Word n → Word n → Nat) : ∀ L : List (Word n),
    wmass a c n (fun x => (L.map (fun P => F P x)).sum) = (L.map (fun P => wmass a c n (F P))).sum := by
  intro L; induction L with
  | nil => exact wmass_nil a c n
  | cons P L ih => simp only [List.map_cons, List.sum_cons]; rw [wmass_add, ih]

theorem wrap_mid {n : Nat} (x : Word (n + 2)) :
    wrap (x 0) (fun i : Fin n => x ⟨i.val + 1, by omega⟩) (x (Fin.last (n + 1))) = x := by
  funext i; unfold wrap
  by_cases h0 : i.val = 0
  · rw [dif_pos h0]; congr 1; exact Fin.ext h0.symm
  · by_cases h1 : i.val = n + 1
    · rw [dif_neg h0, dif_pos h1]; congr 1; exact Fin.ext h1.symm
    · rw [dif_neg h0, dif_neg h1]
      exact congrArg x (Fin.ext (show i.val - 1 + 1 = i.val by omega))

/-- A single word has at least its product weight. -/
theorem weight_le (a c : Nat) : ∀ (n : Nat) (x : Word n),
    weight a c x ≤ wmass a c n (fun y => if y = x then 1 else 0) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro x
    match n with
    | 0 =>
      have : (fun i : Fin 0 => i.elim0) = x := funext fun i => i.elim0
      simp [wmass, weight, prodFin, this]
    | 1 =>
      have e : x = fun _ => x 0 := by funext i; congr 1; exact Fin.ext (by omega)
      simp only [wmass, weight, prodFin, Nat.mul_one]
      cases h : x 0
      · rw [h] at e; rw [if_pos e.symm]; simp
      · rw [h] at e; rw [if_pos e.symm]; simp
    | n + 2 =>
      have h1 := ih n (by omega) (fun i : Fin n => x ⟨i.val + 1, by omega⟩)
      have h2 : wmass a c n (fun y => if y = (fun i : Fin n => x ⟨i.val + 1, by omega⟩) then 1 else 0)
          ≤ wmass a c n (fun z => if wrap (x 0) z (x (Fin.last (n + 1))) = x then 1 else 0) := by
        apply wmass_mono; intro z; split
        · next h => rw [h, if_pos (wrap_mid x)]; exact Nat.le_refl _
        · exact Nat.zero_le _
      have h3 := Nat.le_trans h1 h2
      have e : weight a c x = bw a c (x 0) * bw a c (x (Fin.last (n + 1)))
          * weight a c (fun i : Fin n => x ⟨i.val + 1, by omega⟩) := prodFin_ends n _
      rw [e]
      have h4 := Nat.mul_le_mul_left (bw a c (x 0) * bw a c (x (Fin.last (n + 1)))) h3
      refine Nat.le_trans h4 ?_
      simp only [wmass]
      cases x 0 <;> cases x (Fin.last (n + 1)) <;> omega

theorem sum_point {α : Type} (P : α → Prop) (y : α) : ∀ W : List α, W.Nodup → (∀ x, x ∈ W → P x) →
    (W.map (fun x => if y = x then 1 else 0)).sum ≤ ind (P y) := by
  intro W; induction W with
  | nil => intro _ _; exact Nat.zero_le _
  | cons x W ih =>
    intro hn hP
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    simp only [List.map_cons, List.sum_cons]
    by_cases e : y = x
    · subst e
      have hz : ∀ V : List α, y ∉ V → (V.map (fun x => if y = x then 1 else 0)).sum = 0 := by
        intro V; induction V with
        | nil => intro _; rfl
        | cons v V iv =>
          intro hv; simp only [List.map_cons, List.sum_cons]
          rw [if_neg (fun e => hv (by rw [e]; exact List.mem_cons_self)),
            iv (fun h => hv (List.mem_cons_of_mem _ h))]
      rw [hz W h1, if_pos rfl]; unfold ind; rw [if_pos (hP y List.mem_cons_self)]; omega
    · rw [if_neg e, Nat.zero_add]; exact ih h2 (fun x hx => hP x (List.mem_cons_of_mem _ hx))

theorem sum_weight_le (a c : Nat) {n : Nat} (P : Word n → Prop) (W : List (Word n)) (hn : W.Nodup)
    (hP : ∀ x, x ∈ W → P x) : (W.map (weight a c)).sum ≤ wmass a c n (fun x => ind (P x)) := by
  refine Nat.le_trans (sum_map_mono W _ _ (fun x => weight_le a c n x)) ?_
  rw [← wmass_lsum a c n (fun x y => if y = x then 1 else 0) W]
  exact wmass_mono a c n _ _ (fun y => sum_point P y W hn hP)

/-- **Theorem 1.** Fix `K₀ ≥ 1`. There are integers `b₁ < b₂` and `n₀` such that for all `n ≥ n₀`
and all positive integers `a ≤ K₀ c`, `c ≤ K₀ a`: any list of distinct words of length `n`, each
ambiguous for the two moments, has total weight at most `(b₁/b₂)^⌊n/2⌋ (a+c)^n`. Here a word has
weight `a^{#ones} c^{#zeros}`, that is, `(a+c)^n` times its probability for bits that are
independent and equal to 1 with probability `a/(a+c)`. -/
theorem theorem1_explicit (K₀ : Nat) (hK₀ : 1 ≤ K₀) :
    ∃ b1 b2 : Nat, b1 < b2 ∧ ∃ n0, ∀ n, n0 ≤ n → ∀ a c : Nat, 1 ≤ a → 1 ≤ c →
      a ≤ K₀ * c → c ≤ K₀ * a →
      ∀ W : List (Word n), W.Nodup → (∀ x, x ∈ W → AmbiguousMoments x) →
        b2 ^ (n / 2) * (W.map (weight a c)).sum ≤ b1 ^ (n / 2) * (a + c) ^ n := by
  obtain ⟨b1, b2, hb, n0, h⟩ := theorem1 K₀ hK₀
  exact ⟨b1, b2, hb, n0, fun n hn a c ha hc h1 h2 W hW hP =>
    Nat.le_trans (Nat.mul_le_mul_left _ (sum_weight_le a c _ W hW hP)) (h n hn a c ha hc h1 h2)⟩

/-- The same bound for ambiguity with full composition data. -/
theorem theorem1_full (K₀ : Nat) (hK₀ : 1 ≤ K₀) :
    ∃ b1 b2 : Nat, b1 < b2 ∧ ∃ n0, ∀ n, n0 ≤ n → ∀ a c : Nat, 1 ≤ a → 1 ≤ c →
      a ≤ K₀ * c → c ≤ K₀ * a →
      ∀ W : List (Word n), W.Nodup → (∀ x, x ∈ W → AmbiguousFull x) →
        b2 ^ (n / 2) * (W.map (weight a c)).sum ≤ b1 ^ (n / 2) * (a + c) ^ n := by
  obtain ⟨b1, b2, hb, n0, h⟩ := theorem1_explicit K₀ hK₀
  exact ⟨b1, b2, hb, n0, fun n hn a c ha hc h1 h2 W hW hP =>
    h n hn a c ha hc h1 h2 W hW (fun x hx => ambiguousFull_moments (hP x hx))⟩

/-! ## Words over a larger alphabet -/

theorem awrap_mid {k n : Nat} (x : AWord k (n + 2)) :
    awrap (x 0) (fun i : Fin n => x ⟨i.val + 1, by omega⟩) (x (Fin.last (n + 1))) = x := by
  funext i; unfold awrap
  by_cases h0 : i.val = 0
  · rw [dif_pos h0]; congr 1; exact Fin.ext h0.symm
  · by_cases h1 : i.val = n + 1
    · rw [dif_neg h0, dif_pos h1]; congr 1; exact Fin.ext h1.symm
    · rw [dif_neg h0, dif_neg h1]
      exact congrArg x (Fin.ext (show i.val - 1 + 1 = i.val by omega))

theorem aweight_le {k : Nat} (w : Fin k → Nat) : ∀ (n : Nat) (x : AWord k n),
    aweight w x ≤ amass w n (fun y => if y = x then 1 else 0) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro x
    match n with
    | 0 =>
      have : (fun i : Fin 0 => i.elim0) = x := funext fun i => i.elim0
      simp [amass, aweight, prodFin, this]
    | 1 =>
      have e : (fun _ => x 0) = x := by funext i; congr 1; exact Fin.ext (by omega)
      have := le_lsum (fun e => w e * (if (fun _ : Fin 1 => e) = x then 1 else 0)) (List.finRange k) (x 0)
        (mem_finRange' _)
      simp only [if_pos e] at this
      exact this
    | n + 2 =>
      have h1 := ih n (by omega) (fun i : Fin n => x ⟨i.val + 1, by omega⟩)
      have h2 : amass w n (fun y => if y = (fun i : Fin n => x ⟨i.val + 1, by omega⟩) then 1 else 0)
          ≤ amass w n (fun z => if awrap (x 0) z (x (Fin.last (n + 1))) = x then 1 else 0) := by
        apply amass_mono; intro z; split
        · next h => rw [h, if_pos (awrap_mid x)]; exact Nat.le_refl _
        · exact Nat.zero_le _
      have e : aweight w x = w (x 0) * w (x (Fin.last (n + 1)))
          * aweight w (fun i : Fin n => x ⟨i.val + 1, by omega⟩) := prodFin_ends n _
      rw [e]
      refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans h1 h2)) ?_
      simp only [amass]
      refine Nat.le_trans ?_ (le_lsum (fun e => ((List.finRange k).map (fun e' =>
        w e * w e' * amass w n (fun z => if awrap e z e' = x then 1 else 0))).sum) (List.finRange k) (x 0) (mem_finRange' _))
      exact le_lsum (fun e' => w (x 0) * w e' * amass w n (fun z => if awrap (x 0) z e' = x then 1 else 0))
        (List.finRange k) (x (Fin.last (n + 1))) (mem_finRange' _)

/-- **Alphabet version.** Letters of `Fin k` have weights `w e ≥ 1` (probability `w e / Σ w`). Any list
of distinct words, each having a word outside `{x, x^R}` with the same two moments for every
singleton and pair indicator, has total weight at most `k² (b₁/b₂)^⌊n/2⌋ (Σ w)^n` for large `n`. -/
theorem alphabet_explicit (k : Nat) (w : Fin k → Nat) (hw : ∀ e, 1 ≤ w e) :
    ∃ b1 b2 : Nat, b1 < b2 ∧ ∃ n0, ∀ n, n0 ≤ n →
      ∀ W : List (AWord k n), W.Nodup → (∀ x, x ∈ W → AmbiguousJoint x) →
        b2 ^ (n / 2) * (W.map (aweight w)).sum
          ≤ k * k * (b1 ^ (n / 2) * ((List.finRange k).map w).sum ^ n) := by
  obtain ⟨b1, b2, hb, n0, h⟩ := alphabet_theorem1 k w hw
  refine ⟨b1, b2, hb, n0, fun n hn W hW hP => Nat.le_trans (Nat.mul_le_mul_left _ ?_) (h n hn)⟩
  refine Nat.le_trans (sum_map_mono W _ _ (fun x => aweight_le w n x)) ?_
  rw [← amass_lsum w n (fun (x y : AWord k n) => if y = x then 1 else 0) W]
  exact amass_mono w n _ _ (fun y => sum_point AmbiguousJoint y W hW hP)

end Moments
