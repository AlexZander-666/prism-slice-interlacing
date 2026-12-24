import Prism.RayBound
open Real

/-! Decay at the two ends for every individual nonempty label. -/
namespace Prism
noncomputable section

variable {k l n j i : ℕ} {u v w x y : ℝ}

def near (u : ℝ) := min u u⁻¹
def budget (k n : ℕ) (u : ℝ) := (n:ℝ)*near u/k
def discount (k n : ℕ) (u : ℝ) := exp (-(budget k n u / 400))
def penalty (k n : ℕ) (u : ℝ) := near u * discount k n u

lemma near_left (hu : 0 < u) (h : u ≤ 1) : near u = u :=
  min_eq_left (h.trans ((one_le_inv₀ hu).mpr h))

lemma near_right (hu : 0 < u) (h : 1 ≤ u) : near u = u⁻¹ :=
  min_eq_right (((inv_le_one₀ hu).mpr h).trans h)

lemma near_pos (hu : 0 < u) : 0 < near u := lt_min hu (inv_pos.mpr hu)

lemma near_le (hu : 0 < u) : near u ≤ 1 :=
  (le_total u 1).elim (fun h ↦ (near_left hu h).trans_le h)
    (fun h ↦ (near_right hu h).trans_le ((inv_le_one₀ hu).mpr h))

lemma penalty_pos (hu : 0 < u) (k n : ℕ) : 0 < penalty k n u :=
  mul_pos (near_pos hu) (exp_pos _)

lemma reciprocal_power (hu : 0 < u) (h1 : 1 ≤ u) (hl : 0 < l)
    (hj : l+j ≤ k) (hn : 2*k ≤ n) :
    smaller k l u ^ j * u^n ≤ (u⁻¹)^j * smaller k l u ^ n :=
  have he : k*j+l*n+l*j ≤ k*n := by
    have h2 := Nat.mul_le_mul_right n hj
    have h3 := Nat.mul_le_mul_left j hn
    have h4 := Nat.mul_le_mul_right j (show l ≤ k by omega)
    nlinarith only [h2,h3,h4]
  have hs : (smaller k l u ^ j * u^n * u^j)^l ≤ (smaller k l u ^ n)^l := by
    rw [mul_pow, mul_pow, pow_right_comm (smaller k l u) j,
      pow_right_comm (smaller k l u) n, smaller_pow hu k hl, pow_right_comm u n l,
      pow_right_comm u j l,← pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add]
    exact pow_le_pow_right₀ h1 he
  have hh := le_of_not_gt fun h ↦ hs.not_gt (pow_lt_pow_left₀ h (pow_pos (smaller_pos hu _ _) _).le hl.ne')
  by rw [inv_pow,le_inv_mul_iff₀ (pow_pos hu _),mul_comm (u^j)]; exact hh


lemma power_discount (hu : 0 < u) (hk : 0 < k) (hj : l+j ≤ k) (n : ℕ) :
    exp (-(near u * loss k l / 400)) ^ n ≤ discount k n u ^ j :=
  have h : (l:ℝ)+j ≤ k := by exact_mod_cast hj
  have he := mul_le_mul_of_nonneg_left h (mul_nonneg (Nat.cast_nonneg n) (near_pos hu).le)
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  by
    rw [discount, budget,← Real.exp_nat_mul, ← Real.exp_nat_mul,Real.exp_le_exp,loss]
    field_simp
    linarith only [he]

lemma priced_left (hu : 0 < u) (h1 : u ≤ 1) (hk : 3 ≤ k) (hl : 0 < l)
    (hb : l < k) (hi : i < l) (hj : l+j ≤ k) (n : ℕ) :
    smaller k l u ^ j * ‖wave l (smaller k l u) i‖ ^ n ≤
      penalty k n u ^ j * ‖pole u (π/k)‖ ^ n :=
  have he := pow_le_pow_left₀ (norm_nonneg _) (radial_ray hk hl hb hi hu h1) n
  have hm := pow_le_pow_left₀ (smaller_pos hu k l).le (smaller_le hl hb.le hu h1) j
  have hd := power_discount hu (by omega : 0 < k) hj n
  by
    rw [near_left hu h1] at hd
    rw [mul_pow,mul_comm] at he
    rw [penalty,near_left hu h1,mul_pow,mul_assoc]
    exact mul_le_mul hm (he.trans (mul_le_mul_of_nonneg_right hd (by positivity)))
      (by positivity) (by positivity)

lemma priced_right (hu : 0 < u) (h1 : 1 ≤ u) (hk : 3 ≤ k) (hl : 0 < l)
    (hb : l < k) (hi : i < l) (hj : l+j ≤ k) (hn : 2*k ≤ n) :
    smaller k l u ^ j * ‖wave l (smaller k l u) i‖ ^ n ≤
      penalty k n u ^ j * ‖pole u (π/k)‖ ^ n :=
  let w := smaller k l u
  let W := ‖wave l w i‖
  let D := ‖pole u (π/k)‖
  have hp : 0 < w := smaller_pos hu _ _
  have he := pow_le_pow_left₀ (mul_nonneg hp.le (norm_nonneg _))
    (wave_le_right hu h1 hk hl hb hi) n
  have hd := power_discount hu (by omega : 0 < k) hj n
  have hr := reciprocal_power hu h1 hl hj hn
  by
    rw [near_right hu h1] at hd
    rw [mul_pow,mul_pow,mul_pow] at he
    apply le_of_mul_le_mul_left _ (pow_pos hp n)
    rw [penalty,near_right hu h1,mul_pow]
    calc
      w^n * (w^j * W^n) = w^j * (w^n * W^n) := by ring
      _ ≤ w^j * (u^n * D^n * discount k n u ^ j) :=
        mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hd (by positivity))) (pow_pos hp _).le
      _ = (w^j * u^n) * (D^n * discount k n u ^ j) := by ring
      _ ≤ (u⁻¹^j * w^n) * (D^n * discount k n u ^ j) :=
        mul_le_mul_of_nonneg_right hr (by unfold discount D; positivity)
      _ = _ := by unfold D w; ring


def atom (k l n j i : ℕ) (u : ℝ) :=
  (branch (u^k) l * twist l^i)^j * wave l (smaller k l u) i ^ n

lemma label_ray (k l i : ℕ) (u : ℝ) :
    branch (u^k) l * twist l ^ i = (smaller k l u : ℂ) * unitDir (ray l i) := by
  rw [branch,twist,mul_assoc,← Complex.exp_nat_mul,← Complex.exp_add,unitDir,ray,smaller]
  push_cast
  congr 2
  ring

lemma node_sum (k l n j : ℕ) (u : ℝ) :
    node n (branch (u^k)) twist l j = (∑ i ∈ Finset.range l, atom k l n j i u)/l := by
  simp only [node,component,atom,wave,pole,label_ray]

lemma atom_abs (hu : 0 < u) (k l n j i : ℕ) :
    ‖atom k l n j i u‖ = smaller k l u ^ j * ‖wave l (smaller k l u) i‖ ^ n := by
  rw [atom,norm_mul,norm_pow,norm_pow,label_ray,norm_mul,dir_norm,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (smaller_pos hu _ _)]

lemma atom_bound (hu : 0 < u) (hk : 3 ≤ k) (hl : 0 < l) (hb : l < k)
    (hi : i < l) (hj : l+j ≤ k) (hn : 2*k ≤ n) :
    ‖atom k l n j i u‖ ≤ penalty k n u ^ j * ‖pole u (π/k)‖ ^ n :=
  (atom_abs hu k l n j i).trans_le ((le_total u 1).elim
    (fun h1 ↦ priced_left hu h1 hk hl hb hi hj n)
    (fun h1 ↦ priced_right hu h1 hk hl hb hi hj hn))

lemma wave_smaller (hu : 0 < u) (hk : 3 ≤ k) (hl : 0 < l) (hb : l < k) (hi : i < l) :
    ‖wave l (smaller k l u) i‖ ≤ ‖pole u (π/k)‖ :=
  have hd := loss_mem hl hb.le
  have h1 : ‖wave l (smaller k l u) i‖ ≤ ‖pole u (π/k)‖ * exp (-(near u * loss k l / 400)) :=
    if hu1 : u ≤ 1 then by rw [near_left hu hu1]; exact radial_ray hk hl hb hi hu hu1
    else
      have hr := le_of_not_ge hu1
      have he := wave_le_right hu hr hk hl hb hi
      have hs := smaller_le hl hb.le (inv_pos.mpr hu) ((inv_le_one₀ hu).mpr hr)
      have hu' : u ≤ smaller k l u := by
        rw [smaller_inv hu] at hs
        exact (inv_le_inv₀ (smaller_pos hu _ _) hu).mp hs
      by
        rw [near_right hu hr]
        apply le_of_mul_le_mul_left _ hu
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right hu' (norm_nonneg _)).trans he
  h1.trans (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (div_nonneg (mul_nonneg (near_pos hu).le hd.1) (by norm_num)))))

end
end Prism
