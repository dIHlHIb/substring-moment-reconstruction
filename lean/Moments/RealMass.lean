import Moments.Explicit
import RelRoots.Reals

/-! Uniform integer estimates for finite iid events extend to real
probabilities. Author dIHlHIb. AI-assisted, without human review. -/
namespace Moments
open RelRoots CRing OField
noncomputable section

/-- Product in the Cauchy reals, in the same order as prodFin. -/
def realProd : (n : Nat) → (Fin n → Real) → Real
  | 0, _ => 1
  | n+1, f => f 0 * realProd n (fun i => f i.succ)

/-- Sum of the probabilities of the listed words for iid letter law p. -/
def iidMass {α : Type} {n : Nat} (p : α → Real) (W : List (Fin n → α)) : Real :=
  sumL (fun x => realProd n (fun i => p (x i))) W

namespace Approx

private theorem reflect {i j : Nat} (h : (nc i : Real) ≤ nc j) : i ≤ j := by
  by_cases z : i ≤ j
  · exact z
  have bad := le_trans _ _ _ (nc_le (show j+1 ≤ i by omega)) h
  have pos : (nc j : Real) < nc (j+1) :=
    lt_of zero_lt_one (by change nc j + 1 - nc j = (1:Real); cring)
  exact (pos bad).elim

/-- The least natural above x overshoots by at most one. -/
private theorem ceiling (x : Real) (hx : 0 < x) :
    ∃ t : Nat, 1 ≤ t ∧ x ≤ nc t ∧ nc t ≤ x + 1 := by
  obtain ⟨m,hm⟩ := arch x
  induction m with
  | zero => exact (hx hm).elim
  | succ m ih =>
    rcases le_total x (nc m) with h|h
    · exact ih h
    · exact ⟨m+1,by omega,hm,add_le _ _ _ h⟩

variable {α : Type}

private theorem sum_ceil (l : List α) (p : α → Real) (w : α → Nat) (D : Nat)
    (hw : ∀ i, nc (w i) ≤ nc D * p i + 1) :
    nc (l.map w).sum ≤ nc D * sumL p l + (nc l.length : Real) := by
  induction l with
  | nil =>
    change (0:Real) ≤ nc D * 0 + 0
    exact le_of_eq (by cring)
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,nc_add,List.length_cons,sumL]
    refine le_trans _ _ _ (add_le_add (hw i) ih) (le_of_eq ?_)
    change _ = nc D * (p i + sumL p l) + (nc l.length + 1)
    cring

/-- K bounds the reciprocal of each letter probability. The rounded
weights still have total at most 2K times *each* weight. -/
theorem approximate (l : List α) (p : α → Real) (K D : Nat)
    (hp : ∀ i, 0 < p i) (hs : sumL p l = 1) (hk : ∀ i, 1 ≤ nc K * p i)
    (hd : 0 < D) (hl : l.length ≤ D) :
    ∃ w : α → Nat, (∀ i, 1 ≤ w i) ∧ (∀ i, nc D * p i ≤ nc (w i)) ∧
      (l.map w).sum ≤ D + l.length ∧ (∀ i, (l.map w).sum ≤ 2*K*w i) := by
  have ex (i : α) := ceiling _ (mul_pos (nc_pos hd) (hp i))
  let w := fun i => Classical.choose (ex i)
  have hw := fun i => Classical.choose_spec (ex i)
  have hsum := sum_ceil l p w D (fun i => (hw i).2.2)
  rw [hs,mul_one,← nc_add] at hsum
  have s := reflect hsum
  refine ⟨w,fun i => (hw i).1,fun i => (hw i).2.1,s,fun i => ?_⟩
  have h1 := mul_le_mul_left (nc_nonneg D) (hk i)
  rw [mul_one,mul_left_comm] at h1
  have h2 := le_trans _ _ _ h1 (mul_le_mul_left (nc_nonneg K) (hw i).2.1)
  rw [← nc_mul] at h2
  have : D ≤ K*w i := reflect h2
  rw [Nat.mul_assoc]
  omega

private theorem product_bound (D : Nat) :
    ∀ n (f : Fin n → Real) (g : Fin n → Nat),
    (∀ i, 0 < f i) → (∀ i, nc D * f i ≤ nc (g i)) →
    0 ≤ realProd n f ∧ nc (D^n) * realProd n f ≤ nc (prodFin n g) := by
  intro n
  induction n with
  | zero =>
    intro f g _ _
    refine ⟨zero_le_one,le_of_eq ?_⟩
    exact mul_one _
  | succ n ih =>
    intro f g pos ub
    obtain ⟨hp,hb⟩ := ih (fun i => f i.succ) (fun i => g i.succ)
      (fun i => pos _) (fun i => ub _)
    rw [realProd,prodFin,Nat.pow_succ,nc_mul,nc_mul]
    refine ⟨mul_nonneg _ _ (le_of_lt (pos 0)) hp,?_⟩
    refine le_trans _ _ _ (le_of_eq ?_) (mul_le_mul (ub 0) hb
      (mul_nonneg _ _ (nc_nonneg _) hp) (nc_nonneg _))
    cring

private theorem mass_bound {n : Nat} (p : α → Real) (w : α → Nat) (D : Nat)
    (pos : ∀ i, 0 < p i) (ub : ∀ i, nc D * p i ≤ nc (w i)) (W : List (Fin n → α)) :
    nc (D^n) * iidMass p W ≤
      nc (W.map (fun x => prodFin n (fun i => w (x i)))).sum := by
  unfold iidMass
  induction W with
  | nil => exact le_of_eq (mul_zero _)
  | cons x W ih =>
    rw [sumL,mul_add,List.map_cons,List.sum_cons,nc_add]
    exact add_le_add (product_bound D n _ _ (fun i => pos (x i)) (fun i => ub (x i))).2 ih

/-- A deliberately coarse error term independent of D. The length n
is fixed before we take D arbitrarily large. -/
private theorem inflation (D k n : Nat) (hk : k ≤ D) :
    D * (D+k)^n ≤ D^n * (D + (k+2)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ D,Nat.pow_succ (k+2),← Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_right _ ih) ?_
    rw [Nat.mul_assoc,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have h := Nat.mul_le_mul_left ((k+2)^n) hk
    have h' := Nat.le_mul_of_pos_right (D*k) (Nat.pow_pos (n:=n) (a:=k+2) (by omega))
    let L := (k+2)^n
    change (D+L)*(D+k) ≤ D*(D+L*(k+2))
    have eq : D*(D+L*(k+2)) = D*D + D*k*L + (L*D + L*D) := by
      rw [Nat.mul_add, Nat.mul_add L, Nat.mul_two, Nat.mul_add D (L*k),
        Nat.mul_add D L L]
      ac_rfl
    rw [eq,Nat.add_mul,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add_left h' _) (Nat.add_le_add_left h _)

/-- Transfer a homogeneous integer estimate for a fixed event to the
actual sum of products of real probabilities. -/
theorem transfer (l : List α) (p : α → Real) (K : Nat)
    (hp : ∀ i, 0 < p i) (hs : sumL p l = 1) (hk : ∀ i, 1 ≤ nc K * p i)
    {n : Nat} (W : List (Fin n → α)) (A B : Nat)
    (integer : ∀ w : α → Nat, (∀ i, 1 ≤ w i) →
      (∀ i, (l.map w).sum ≤ 2*K*w i) →
      B * (W.map (fun x => prodFin n (fun i => w (x i)))).sum ≤ A * (l.map w).sum ^ n) :
    nc B * iidMass p W ≤ nc A := by
  apply Classical.byContradiction
  intro bad
  have gap := sub_pos (not_le.mp bad)
  let L := (l.length + 2)^n
  obtain ⟨m,hm⟩ := arch' (a:=nc A * nc L) gap
  let D := m + l.length + 1
  have hd : 0 < D := by unfold D; omega
  have hl : l.length ≤ D := by unfold D; omega
  have hm' := mul_le_mul (nc_le (show m ≤ D by unfold D; omega))
    (le_refl _) (le_of_lt gap) (nc_nonneg D)
  have strict : nc A * nc (D + L) < nc D * (nc B * iidMass p W) := by
    rw [nc_add]
    exact lt_of (sub_pos (lt_of_lt_of_le hm hm')) (by cring)
  obtain ⟨w,pos,ub,s,t⟩ := approximate l p K D hp hs hk hd hl
  have h := integer w pos t
  have h' := Nat.le_trans h (Nat.mul_le_mul_left A (Nat.pow_le_pow_left s n))
  have h'' := Nat.le_trans (Nat.mul_le_mul_left D h') (show
      D * (A * (D + l.length)^n) ≤ D^n * (A * (D + L)) from by
    rw [Nat.mul_left_comm D A, Nat.mul_left_comm (D^n) A]
    exact Nat.mul_le_mul_left A (inflation D l.length n hl))
  have r := nc_le (K:=Real) h''
  rw [nc_mul,nc_mul,nc_mul,nc_mul] at r
  have bound := mul_le_mul_left (nc_nonneg (K:=Real) D)
    (mul_le_mul_left (nc_nonneg B) (mass_bound p w D hp ub W))
  apply mul_lt_mul_left (nc_pos (Nat.pow_pos (n:=n) hd)) strict
  exact le_trans _ _ _ (le_of_eq (by cring)) (le_trans _ _ _ bound r)

end Approx
end
end Moments
