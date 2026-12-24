import Prism.Euler
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Nat.Choose.Bounds

open Filter Finset Topology Asymptotics

/-! Restricted exponentials as limits of binomial steps. -/
namespace Prism
noncomputable section

variable {p : ℕ → ℝ} {y s : ℝ} {i n k : ℕ}

def rotSum (p : ℕ → ℝ) (y : ℝ) (i : ℕ) :=
  ∑' j : ℕ, y^j / j.factorial * p (i+j)

def rotPoly (p : ℕ → ℝ) (s : ℝ) (n i : ℕ) :=
  ∑ j ∈ range (n+1), (n.choose j : ℝ) * s^j * p (i+j)

lemma rotPoly_sum (p : ℕ → ℝ) (s : ℝ) (n i : ℕ) :
    HasSum (fun j : ℕ ↦ (n.choose j : ℝ) * s^j * p (i+j)) (rotPoly p s n i) :=
  hasSum_sum_of_ne_finset_zero fun j hj ↦ by
    simp only [Nat.choose_eq_zero_of_lt (Nat.le_of_not_gt <| mt mem_range.mpr hj),
      Nat.cast_zero, zero_mul]

lemma scaled_choose (n j : ℕ) (hn : 0 < n) (y : ℝ) :
    ((n : ℝ)^j / j.factorial) * (y/n)^j = y^j/j.factorial := by
  rw [div_pow, div_mul_div_comm, mul_comm ((n : ℝ)^j), mul_comm (j.factorial : ℝ)]
  field_simp

lemma choose_tendsto (y : ℝ) (j : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.choose j : ℝ) * (y/n)^j) atTop (𝓝 (y^j / j.factorial)) :=
  have he : ∀ᶠ n : ℕ in atTop, ((n : ℝ)^j / j.factorial) * (y/n)^j = y^j/j.factorial :=
    (eventually_gt_atTop 0).mono fun n hn ↦ scaled_choose n j hn y
  ((isEquivalent_choose j).mul IsEquivalent.refl).tendsto_nhds_iff.mpr
    (tendsto_const_nhds.congr' (he.mono fun _ h ↦ h.symm))


lemma rotPoly_tendsto (hp : ∀ i, |p i| ≤ 1) (hy : 0 ≤ y) (i : ℕ) :
    Tendsto (fun n : ℕ ↦ rotPoly p (y/n) n i) atTop (𝓝 (rotSum p y i)) :=
  let f := fun n j : ℕ ↦ (n.choose j : ℝ) * (y/n)^j * p (i+j)
  let g := fun j : ℕ ↦ y^j / j.factorial * p (i+j)
  have hh : ∀ j, Tendsto (fun n ↦ f n j) atTop (𝓝 (g j)) :=
    fun j ↦ (choose_tendsto y j).mul tendsto_const_nhds
  have hb : ∀ᶠ n in atTop, ∀ j, ‖f n j‖ ≤ y^j / j.factorial :=
    (eventually_gt_atTop 0).mono fun n hn j ↦
      have hx : 0 ≤ (n.choose j : ℝ) * (y/n)^j := by positivity
      calc
        _ = (n.choose j : ℝ) * (y/n)^j * |p (i+j)| := by
          simp only [Real.norm_eq_abs, f, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
            abs_of_nonneg (div_nonneg hy (Nat.cast_nonneg n)), abs_pow]
        _ ≤ _ := (mul_le_of_le_one_right hx (hp _)).trans
          ((mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div j n) (by positivity)).trans_eq
            (scaled_choose n j hn y))
  (tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial y) hh hb).congr
    fun _ ↦ (rotPoly_sum _ _ _ _).tsum_eq


lemma rotPoly_succ (p : ℕ → ℝ) (s : ℝ) (n i : ℕ) :
    rotPoly p s (n+1) i = rotPoly p s n i + s * rotPoly p s n (i+1) :=
  have h0 : ∑ j ∈ range (n+1), (n.choose (j+1) : ℝ) * s^(j+1) * p (i+(j+1)) =
      ∑ j ∈ range n, (n.choose (j+1) : ℝ) * s^(j+1) * p (i+(j+1)) := by
    rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero,
      zero_mul, zero_mul, add_zero]
  have h1 : ∀ j : ℕ, ((n+1).choose (j+1) : ℝ) * s^(j+1) * p (i+(j+1)) =
      (n.choose (j+1) : ℝ) * s^(j+1) * p (i+(j+1)) +
        s * ((n.choose j : ℝ) * s^j * p (i+1+j)) :=
    fun j ↦ by rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ,
      show i+1+j = i+(j+1) by omega]; ring
  by
    unfold rotPoly
    rw [sum_range_succ', sum_range_succ' (n := n) (f := fun j ↦
      (n.choose j : ℝ) * s^j * p (i+j))]

    simp only [h1, Nat.choose_zero_right, sum_add_distrib, h0, ← mul_sum,
      add_right_comm (∑ j ∈ range n, (n.choose (j+1) : ℝ) * s^(j+1) * p (i+(j+1)))]


def AntiP (k : ℕ) (p : ℕ → ℝ) := ∀ i, p (i+k) = -p i

lemma AntiP.poly (hp : AntiP k p) (s : ℝ) (n : ℕ) :
    AntiP k (rotPoly p s n) :=
  fun i ↦ by
    simp only [rotPoly, Nat.add_right_comm i k, hp _, mul_neg, sum_neg_distrib]

lemma OneChange.congr {a b : ℕ → ℝ} (h : OneChange a k)
    (he : ∀ i < k, a i = b i) : OneChange b k :=
  let ⟨q, σ, hs⟩ := h
  ⟨q, σ, hs.sign, hs.start, hs.stop, fun i hi ↦ by
    rw [← he i (hi.trans_le hs.stop)]
    exact hs.left i hi,
    fun i hi hq ↦ by rw [← he i hi]; exact hs.right _ hi hq⟩

lemma AntiP.poly_switch (hp : AntiP k p) (h : OneChange p k) (hs : 0 ≤ s) (n : ℕ) :
    OneChange (rotPoly p s n) k :=
  Nat.rec (motive := fun m ↦ OneChange (rotPoly p s m) k)
    (h.congr fun i _ ↦ by simp [rotPoly]) (fun m hm ↦
      (hm.step hs).congr fun i _ ↦
        have he : i+1 = k → rotPoly p s m (i+1) = -rotPoly p s m 0 :=
          fun he ↦ by simpa only [he, zero_add] using hp.poly s m 0
        by
          rw [rotPoly_succ, rotateStep]
          exact congrArg (fun v ↦ rotPoly p s m i + s * v)
            (ite_eq_right_iff.mpr fun hh ↦ (he hh).symm)) n


lemma AntiP.rot_switch (hp : AntiP k p) (h : OneChange p k)
    (hb : ∀ i, |p i| ≤ 1) (hy : 0 ≤ y) : OneChange (rotSum p y) k :=
  OneChange.limit (fun i _ ↦ rotPoly_tendsto hb hy i)
    (fun n ↦ hp.poly_switch h (div_nonneg hy (Nat.cast_nonneg n)) n)

def spike (k r i : ℕ) : ℝ :=
  if i % k = r then (-1 : ℝ)^(i/k) else 0

lemma spike_anti (hk : 0 < k) (r : ℕ) : AntiP k (spike k r) :=
  fun i ↦ by
    simp only [spike, Nat.add_mod_right, Nat.add_div_right _ hk, pow_succ, mul_neg_one]
    split <;> simp only [neg_zero]

lemma spike_le (k r i : ℕ) : |spike k r i| ≤ 1 := by
  simp only [spike, apply_ite abs, abs_neg_one_pow, abs_zero]
  split <;> norm_num

lemma spike_switch (hk : 0 < k) (r : ℕ) : OneChange (spike k r) k :=
  (oneChange_single hk r).congr fun i hi ↦ by
    simp only [spike, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, pow_zero]

theorem cyclic_switch (hk : 0 < k) (r : ℕ) (hy : 0 ≤ y) :
    OneChange (rotSum (spike k r) y) k :=
  (spike_anti hk r).rot_switch (spike_switch hk r) (spike_le _ _) hy

end
end Prism

