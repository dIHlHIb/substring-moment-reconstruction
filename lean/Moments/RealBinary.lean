import Moments.RealMass
/-! The binary theorem for arbitrary real biases, including the
probability of the entire event. Author dIHlHIb. AI-assisted, without human review. -/
namespace Moments
open RelRoots CRing OField
noncomputable section

/-- Any predicate on words over a finite alphabet has an exact finite list. -/
theorem event_list {α : Type} (l : List α) (full : ∀ i, i ∈ l) {n : Nat}
    (P : (Fin n → α) → Prop) :
    ∃ W : List (Fin n → α), W.Nodup ∧ ∀ x, x ∈ W ↔ P x := by
  have words : ∀ m, ∃ L : List (Fin m → α), ∀ x, x ∈ L := by
    intro m
    induction m with
    | zero =>
      refine ⟨[fun i => i.elim0],fun x => List.mem_singleton.mpr ?_⟩
      funext i
      exact i.elim0
    | succ m ih =>
      obtain ⟨L,hL⟩ := ih
      let prepend := fun (a : α) (x : Fin m → α) (i : Fin (m+1)) =>
        Fin.cases (motive := fun _ => α) a x i
      refine ⟨l.flatMap (fun a => L.map (prepend a)), fun x => ?_⟩
      refine List.mem_flatMap.mpr ⟨x 0,full _,List.mem_map.mpr
        ⟨fun i => x i.succ,hL _,?_⟩⟩
      funext i
      cases i using Fin.cases <;> rfl
  have select (L : List (Fin n → α)) :
      ∃ W : List (Fin n → α), W.Nodup ∧ ∀ x, x ∈ W ↔ x ∈ L ∧ P x := by
    induction L with
    | nil => exact ⟨[],.nil,by simp⟩
    | cons a L ih =>
      obtain ⟨W,hW,hw⟩ := ih
      by_cases pa : P a
      · by_cases mem : a ∈ L
        · refine ⟨W,hW,fun x => ?_⟩
          rw [hw,List.mem_cons]
          exact ⟨fun h => ⟨Or.inr h.1,h.2⟩,fun h =>
            ⟨h.1.elim (fun e => e.symm ▸ mem) id,h.2⟩⟩
        · refine ⟨a::W,List.nodup_cons.mpr ⟨fun h => mem ((hw a).mp h).1,hW⟩,fun x => ?_⟩
          rw [List.mem_cons,hw,List.mem_cons]
          by_cases e : x = a
          · subst x; simp [pa]
          · simp [e]
      · refine ⟨W,hW,fun x => ?_⟩
        rw [hw,List.mem_cons]
        by_cases e : x = a
        · subst x; simp [pa]
        · simp [e]
  obtain ⟨L,hL⟩ := words n
  obtain ⟨W,nd,hw⟩ := select L
  exact ⟨W,nd,fun x => by rw [hw]; simp [hL x]⟩

def eventMass {α : Type} (l : List α) (full : ∀ i, i ∈ l)
    (p : α → Real) {n : Nat} (P : (Fin n → α) → Prop) : Real :=
  iidMass p (Classical.choose (event_list l full P))

def bernoulli (p : Real) (b : Bool) := if b then p else 1-p

def probability (p : Real) {n : Nat} (P : Word n → Prop) :=
  eventMass [true,false] (by intro i; cases i <;> simp) (bernoulli p) P

/-- Simultaneous geometric estimate, uniform when p and 1-p are at
least 1/K. No rationality assumption. -/
theorem real_uniform (K : Nat) (hk : 1 ≤ K) :
    ∃ b1 b2 : Nat, b1 < b2 ∧ ∃ n0, ∀ n, n0 ≤ n →
      ∀ p : Real, 0 < p → p < 1 → 1 ≤ nc K * p → 1 ≤ nc K * (1-p) →
      ∀ W : List (Word n), W.Nodup → (∀ x, x ∈ W → AmbiguousMoments x) →
        nc (b2 ^ (n/2)) * iidMass (bernoulli p) W ≤ nc (b1 ^ (n/2)) := by
  obtain ⟨b1,b2,hb,n0,h⟩ := theorem1_explicit (2*K) (by omega)
  refine ⟨b1,b2,hb,n0,fun n hn p hp hq hK hK' W nd amb => ?_⟩
  apply Approx.transfer [true,false] _ K
  · intro i; cases i
    · exact sub_pos hq
    · exact hp
  · change p + (1-p + 0) = 1
    cring
  · intro i; cases i
    · exact hK'
    · exact hK
  · intro w pos bound
    have bt := bound true
    have bf := bound false
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at bt bf ⊢
    have eq : w = fun b => if b then w true else w false := by
      funext b; cases b <;> rfl
    have ans := h n hn (w true) (w false) (pos _) (pos _) (by omega) (by omega) W nd amb
    unfold weight at ans
    rw [eq]
    exact ans

theorem reciprocal_bound {α : Type} (p : α → Real) (hp : ∀ i, 0 < p i) (l : List α) :
    ∃ K : Nat, 1 ≤ K ∧ ∀ i ∈ l, 1 ≤ nc K * p i := by
  induction l with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons i l ih =>
    obtain ⟨m,hm⟩ := arch' (a:=1) (hp i)
    obtain ⟨k,hk,g⟩ := ih
    refine ⟨k+m,by omega,fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl|h
    · exact le_trans _ _ _ (le_of_lt hm) (mul_le_mul (nc_le (by omega))
        (le_refl _) (le_of_lt (hp _)) (nc_nonneg _))
    · exact le_trans _ _ _ (g j h) (mul_le_mul (nc_le (by omega))
        (le_refl _) (le_of_lt (hp _)) (nc_nonneg _))

/-- Theorem 1 for every real p in (0,1), for the full events. -/
theorem real_theorem1 (p : Real) (hp : 0 < p) (hq : p < 1) :
    ∃ b1 b2 : Nat, b1 < b2 ∧ ∃ n0, ∀ n, n0 ≤ n →
      nc (b2 ^ (n/2)) * probability p (AmbiguousMoments (n:=n)) ≤ nc (b1 ^ (n/2)) ∧
      nc (b2 ^ (n/2)) * probability p (AmbiguousFull (n:=n)) ≤ nc (b1 ^ (n/2)) := by
  have pos : ∀ b, 0 < bernoulli p b := by
    intro b; cases b
    · exact sub_pos hq
    · exact hp
  obtain ⟨K,hk,g⟩ := reciprocal_bound _ pos [true,false]
  obtain ⟨b1,b2,hb,n0,h⟩ := real_uniform K hk
  refine ⟨b1,b2,hb,n0,fun n hn => ?_⟩
  have mass (P : Word n → Prop) (inc : ∀ x, P x → AmbiguousMoments x) :
      nc (b2 ^ (n/2)) * probability p P ≤ nc (b1 ^ (n/2)) := by
    have hw := Classical.choose_spec (event_list [true,false]
      (by intro i; cases i <;> simp) P)
    exact h n hn p hp hq (g true (by simp)) (g false (by simp)) _ hw.1
      (fun x hx => inc x ((hw.2 x).mp hx))
  exact ⟨mass _ (fun _ a => a),mass _ (fun _ => ambiguousFull_moments)⟩

end
end Moments
