import Moments.Mirror
/-!
# The ordinary convolution identity (1) of the paper

With `H_i = h_1 + ⋯ + h_i` (paper indexing; here `pre (hDiff x y) i`) and likewise `G`,
equal moments give, for every `0 ≤ j ≤ n`,
`Σ_{i ≤ j} H_i G_{j-i} = Σ_{i ≤ j} H_i G_i`,
which is the coefficient form of `H(z) G(z) = U(z) (H ∘ G)(z)` up to degree `n`, and the rows
`Σ_{i=1}^{j-1} h_i G_{j-i} = H_j G_j` used in Section 3.
-/

namespace Moments

theorem pre_total_antisym {f : Nat → Int} {n : Nat} (hf : Antisym f n) : pre f n = 0 := by
  have h := sumTo_rev f n
  have : sumTo (fun i => f (n - 1 - i)) n = - sumTo f n := by
    rw [← sumTo_neg]; exact sumTo_congr (fun i hi => hf i hi)
  unfold pre; omega

theorem pre_symm {f : Nat → Int} {n : Nat} (hf : Antisym f n) (i : Nat) (hi : i ≤ n) :
    pre f (n - i) = pre f i := by
  have h0 := pre_total_antisym hf
  have hs := sumTo_split f (n - i) i
  have e : n - i + i = n := by omega
  rw [e] at hs
  have h2 : sumTo (fun j => f (n - i + j)) i = - sumTo f i := by
    rw [← sumTo_rev, ← sumTo_neg]
    apply sumTo_congr; intro j hj
    have := hf j (by omega)
    have e2 : n - i + (i - 1 - j) = n - 1 - j := by omega
    rw [e2]; exact this
  unfold pre at *; omega

/-- Expansion of a product sum at length `k = n - j` through prefix sums: for antisymmetric
`h, g`, `Σ_i w_{i,k}(h) w_{i,k}(g) = 2 Σ_{i≤j} H_i G_i - 2 Σ_{i≤j} H_i G_{j-i}`. -/
theorem product_expansion {h g : Nat → Int} {n : Nat} (hh : Antisym h n) (hg : Antisym g n)
    (j : Nat) (hj : j ≤ n) :
    sumTo (fun i => win h i (n - j) * win g i (n - j)) (n + 1 - (n - j))
      = 2 * sumTo (fun i => pre h i * pre g i) (j + 1)
        - 2 * sumTo (fun i => pre h i * pre g (j - i)) (j + 1) := by
  have e1 : n + 1 - (n - j) = j + 1 := by omega
  rw [e1]
  let H := pre h; let G := pre g
  have hz' : sumTo (fun i => win h i (n - j) * win g i (n - j)) (j + 1)
      = sumTo (fun i => (H (j - i) - H i) * (G (j - i) - G i)) (j + 1) := by
    apply sumTo_congr; intro i hi
    rw [win_eq_pre, win_eq_pre]
    have a : i + (n - j) = n - (j - i) := by omega
    rw [a, pre_symm hh (j - i) (by omega), pre_symm hg (j - i) (by omega)]
  have expand : ∀ i, (H (j - i) - H i) * (G (j - i) - G i)
      = (H (j - i) * G (j - i) + H i * G i) - (H (j - i) * G i + H i * G (j - i)) := by
    intro i
    generalize H (j - i) = a; generalize H i = b; generalize G (j - i) = c; generalize G i = d
    simp only [Int.sub_mul, Int.mul_sub]; omega
  rw [sumTo_congr (fun i _ => expand i), sumTo_sub, sumTo_add, sumTo_add] at hz'
  have r1 : sumTo (fun i => H (j - i) * G (j - i)) (j + 1) = sumTo (fun i => H i * G i) (j + 1) := by
    rw [← sumTo_rev (fun i => H i * G i)]; apply sumTo_congr; intro i hi
    have : j + 1 - 1 - i = j - i := by omega
    rw [this]
  have r2 : sumTo (fun i => H (j - i) * G i) (j + 1) = sumTo (fun i => H i * G (j - i)) (j + 1) := by
    rw [← sumTo_rev (fun i => H i * G (j - i))]; apply sumTo_congr; intro i hi
    have a : j + 1 - 1 - i = j - i := by omega
    have b : j - (j - i) = i := by omega
    rw [a, b]
  rw [r1, r2] at hz'
  rw [hz']
  show sumTo (fun i => H i * G i) (j + 1) + sumTo (fun i => H i * G i) (j + 1) -
      (sumTo (fun i => H i * G (j - i)) (j + 1) + sumTo (fun i => H i * G (j - i)) (j + 1))
    = 2 * sumTo (fun i => H i * G i) (j + 1) - 2 * sumTo (fun i => H i * G (j - i)) (j + 1)
  omega

theorem identity_one_aux {h g : Nat → Int} {n : Nat} (hh : Antisym h n) (hg : Antisym g n)
    (j : Nat) (hj : j < n)
    (hz : sumTo (fun i => win h i (n - j) * win g i (n - j)) (n + 1 - (n - j)) = 0) :
    sumTo (fun i => pre h i * pre g (j - i)) (j + 1) = sumTo (fun i => pre h i * pre g i) (j + 1) := by
  rw [product_expansion hh hg j (by omega)] at hz
  omega

/-- **Identity (1).** Equal moments imply `Σ_{i≤j} H_i G_{j-i} = Σ_{i≤j} H_i G_i` for all
`0 ≤ j ≤ n`, where `H, G` are the prefix sums of `h = x - y`, `g = x - y^R`. -/
theorem identity_one {n : Nat} {x y : Word n} (hxy : SameMoments x y) (j : Nat) (hj : j ≤ n) :
    sumTo (fun i => pre (hDiff x y) i * pre (gDiff x y) (j - i)) (j + 1)
      = sumTo (fun i => pre (hDiff x y) i * pre (gDiff x y) i) (j + 1) := by
  obtain ⟨hm, hp⟩ := (sameMoments_iff x y).1 hxy
  have hh := hDiff_antisym hm
  have hg := gDiff_antisym hm
  by_cases hjn : j < n
  · exact identity_one_aux hh hg j hjn (hp (n - j) (by omega) (by omega))
  · have : j = n := by omega
    subst this
    apply sumTo_congr; intro i hi
    rw [pre_symm hg i (by omega)]

/-- **Rows of Section 3.** For `1 ≤ j ≤ n`: `Σ_{i=1}^{j-1} h_i G_{j-i} = H_j G_j`
(here `h_i = hDiff x y (i-1)` in the paper's indexing). -/
theorem rows {n : Nat} {x y : Word n} (hxy : SameMoments x y) (j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n) :
    sumTo (fun i => hDiff x y i * pre (gDiff x y) (j - 1 - i)) (j - 1)
      = pre (hDiff x y) j * pre (gDiff x y) j := by
  let h := hDiff x y; let G := pre (gDiff x y); let H := pre h
  have I1 := identity_one hxy j hj
  have I0 := identity_one hxy (j - 1) (by omega)
  have ej : j - 1 + 1 = j := by omega
  rw [ej] at I0
  -- LHS of I1 minus LHS of I0 telescopes into the row sum
  have tele : sumTo (fun i => H i * G (j - i)) (j + 1)
      - sumTo (fun i => H i * G (j - 1 - i)) j
      = sumTo (fun i => h i * G (j - 1 - i)) (j - 1) := by
    rw [sumTo_succ' (fun i => H i * G (j - i))]
    have g0 : G 0 = 0 := rfl
    have hH0 : H 0 = 0 := rfl
    have split1 : sumTo (fun i => H (i + 1) * G (j - (i + 1))) j
        = sumTo (fun i => (H i + h i) * G (j - 1 - i)) j :=
      sumTo_congr (fun i _ => by
        show (pre h (i+1)) * G (j - (i + 1)) = (H i + h i) * G (j - 1 - i)
        rw [pre_succ]; congr 2; omega)
    rw [split1]
    have spl : sumTo (fun i => (H i + h i) * G (j - 1 - i)) j
        = sumTo (fun i => H i * G (j - 1 - i)) j + sumTo (fun i => h i * G (j - 1 - i)) j := by
      rw [← sumTo_add]; exact sumTo_congr (fun i _ => Int.add_mul _ _ _)
    rw [spl, hH0, Int.zero_mul, Int.zero_add]
    have last : sumTo (fun i => h i * G (j - 1 - i)) j
        = sumTo (fun i => h i * G (j - 1 - i)) (j - 1) := by
      have := sumTo_succ (fun i => h i * G (j - 1 - i)) (j - 1)
      rw [ej] at this; rw [this]
      have : j - 1 - (j - 1) = 0 := by omega
      simp only [this, g0, Int.mul_zero, Int.add_zero]
    rw [last]; omega
  have diag : sumTo (fun i => H i * G i) (j + 1) - sumTo (fun i => H i * G i) j = H j * G j := by
    rw [sumTo_succ]; omega
  show sumTo (fun i => h i * G (j - 1 - i)) (j - 1) = H j * G j
  rw [← tele, ← diag]
  show sumTo (fun i => H i * G (j - i)) (j + 1) - sumTo (fun i => H i * G (j - 1 - i)) j
    = sumTo (fun i => H i * G i) (j + 1) - sumTo (fun i => H i * G i) j
  rw [I1, I0]

end Moments

namespace Moments

/-- **Upper half of identity (1)** (coefficients `n + t` for `0 ≤ t ≤ n`), by the symmetry
`H_i = H_{n-i}`: `Σ_{t≤i≤n} H_i G_{n+t-i} = Σ_{t≤i≤n} H_i G_i`. -/
theorem identity_one_upper {n : Nat} {x y : Word n} (hxy : SameMoments x y) (t : Nat) (ht : t ≤ n) :
    sumTo (fun i => pre (hDiff x y) (t + i) * pre (gDiff x y) (n - i)) (n - t + 1)
      = sumTo (fun i => pre (hDiff x y) (t + i) * pre (gDiff x y) (t + i)) (n - t + 1) := by
  obtain ⟨hm, _⟩ := (sameMoments_iff x y).1 hxy
  have hh := hDiff_antisym hm
  have hg := gDiff_antisym hm
  have I := identity_one hxy (n - t) (by omega)
  have L : sumTo (fun i => pre (hDiff x y) (t + i) * pre (gDiff x y) (n - i)) (n - t + 1)
      = sumTo (fun i => pre (hDiff x y) i * pre (gDiff x y) (n - t - i)) (n - t + 1) := by
    rw [← sumTo_rev (fun i => pre (hDiff x y) i * pre (gDiff x y) (n - t - i))]
    apply sumTo_congr; intro i hi
    have a : n - t + 1 - 1 - i = n - (t + i) := by omega
    have b : n - t - (n - (t + i)) = i := by omega
    rw [a, b, pre_symm hh (t + i) (by omega), pre_symm hg i (by omega)]
  have R : sumTo (fun i => pre (hDiff x y) (t + i) * pre (gDiff x y) (t + i)) (n - t + 1)
      = sumTo (fun i => pre (hDiff x y) i * pre (gDiff x y) i) (n - t + 1) := by
    rw [← sumTo_rev (fun i => pre (hDiff x y) i * pre (gDiff x y) i)]
    apply sumTo_congr; intro i hi
    have a : n - t + 1 - 1 - i = n - (t + i) := by omega
    rw [a, pre_symm hh (t + i) (by omega), pre_symm hg (t + i) (by omega)]
  rw [L, R, I]

end Moments
