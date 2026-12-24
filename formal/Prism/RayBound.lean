import Prism.RadialStep
open Real

/-! Distance bounds for all the odd rays, including the real ray. -/
namespace Prism
noncomputable section

variable {k l i j : ℕ} {u v w θ β x y a : ℝ}

lemma turn_cos (hθ : 0 ≤ θ) (hl : θ ≤ β) (hu : β ≤ 2*π-θ) :
    cos β ≤ cos θ :=
  if h : β ≤ π then cos_le_cos_of_nonneg_of_le_pi hθ h hl
  else by
    rw [← Real.cos_two_pi_sub β]
    exact cos_le_cos_of_nonneg_of_le_pi hθ (by linarith) (by linarith)

lemma ray_cos (hl : 0 < l) (hi : i < l) :
    cos (ray l i) ≤ cos (π/l) :=
  have hp : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have ht : 0 < π/l := by positivity
  have hx : (i:ℝ)+1 ≤ l := by exact_mod_cast hi
  have he := mul_div_cancel₀ π hp.ne'
  turn_cos ht.le (by unfold ray; linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) ht.le])
    (by unfold ray; linarith only [mul_le_mul_of_nonneg_right hx ht.le,he])

lemma ray_dist (hv : 0 < v) (hl : 0 < l) (hi : i < l) :
    distSq v (π/l) ≤ distSq v (ray l i) := by
  unfold distSq
  linarith only [mul_le_mul_of_nonneg_left (ray_cos hl hi) hv.le]

lemma exp_scale (ha : 0 ≤ a) (hb : a ≤ 1) : exp (a/2) ≤ 1+a :=
  have hp := add_one_le_exp (-(a/2))
  have hq := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+a by positivity)
  by
    rw [exp_neg, ← div_eq_mul_inv] at hq
    exact (one_le_div (exp_pos _)).mp (by
      linarith only [hq, mul_le_mul_of_nonneg_left hb ha])


lemma pole_sq (v θ : ℝ) : ‖pole v θ‖^2 = (distSq v θ)⁻¹ := by
  rw [pole,norm_inv,inv_pow,dist_unit]

lemma pole_decay (ht : 0 < distSq v θ) (ha : 0 ≤ a) (hb : a ≤ 1)
    (h : (1+a)*distSq v θ ≤ distSq w β) :
    ‖pole w β‖ ≤ ‖pole v θ‖ * exp (-(a/4)) :=
  have he := (mul_le_mul_of_nonneg_right (exp_scale ha hb) ht.le).trans h
  have hh := (inv_le_inv₀ (h.trans_lt' (by positivity : 0 < (1+a)*distSq v θ))
    (mul_pos (exp_pos (a/2)) ht)).mpr he
  by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,pole_sq,pole_sq,← exp_nat_mul,Nat.cast_ofNat,
      show 2 * -(a/4) = -(a/2) by ring, exp_neg, ←mul_inv, mul_comm]
    exact hh

lemma dist_axis (hk : 0 < k) (hv : 0 < v) : 0 < distSq v (π/k) :=
  dist_pos hv (by positivity) (div_le_self pi_pos.le (by exact_mod_cast hk : 1 ≤ (k:ℝ)))

lemma radial_ray (hk : 3 ≤ k) (hl : 0 < l) (hb : l < k) (hi : i < l)
    (hv : 0 < v) (h1 : v ≤ 1) :
    ‖wave l (smaller k l v) i‖ ≤ ‖pole v (π/k)‖ * exp (-(v * loss k l / 400)) :=
  have he := (radial_sq hk hl hb hv h1).trans
    (ray_dist (Real.rpow_pos_of_pos (pow_pos hv k) _) hl hi)
  have hd := loss_mem hl hb.le
  have hh := mul_le_mul h1 hd.2 hd.1 zero_le_one
  by
    rw [show v * loss k l / 400 = v * loss k l / 100 / 4 by ring]
    exact pole_decay (dist_axis (by omega) hv)
      (div_nonneg (mul_nonneg hv.le hd.1) (by norm_num)) (by linarith only [hh]) he


lemma pole_reflect (hu : 0 < u) (θ : ℝ) :
    ‖pole u⁻¹ θ‖ = u * ‖pole u θ‖ :=
  have he : distSq u⁻¹ θ = (u^2)⁻¹ * distSq u θ := by
    unfold distSq
    field_simp
    ring
  have hh : ‖pole u⁻¹ θ‖^2 = (u * ‖pole u θ‖)^2 := by
    rw [mul_pow,pole_sq,pole_sq,he,mul_inv,inv_inv]
  (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hh

lemma smaller_inv (hu : 0 < u) (k l : ℕ) : smaller k l u⁻¹ = (smaller k l u)⁻¹ := by
  rw [smaller,smaller,inv_pow,Real.inv_rpow (pow_pos hu _).le]

lemma smaller_pow (hu : 0 < u) (k : ℕ) (hl : 0 < l) : (smaller k l u)^l = u^k :=
  Real.rpow_inv_natCast_pow (pow_pos hu _).le hl.ne'

lemma smaller_pos (hu : 0 < u) (k l : ℕ) : 0 < smaller k l u :=
  Real.rpow_pos_of_pos (pow_pos hu _) _

lemma wave_le_right (hu : 0 < u) (hu1 : 1 ≤ u)
    (hk : 3 ≤ k) (hl : 0 < l) (hb : l < k) (hi : i < l) :
    smaller k l u * ‖wave l (smaller k l u) i‖ ≤
      u * ‖pole u (π/k)‖ * exp (-(u⁻¹ * loss k l / 400)) := by
  have hh := radial_ray hk hl hb hi (inv_pos.mpr hu) (inv_le_one_of_one_le₀ hu1)
  rw [wave,smaller_inv hu, pole_reflect (smaller_pos hu _ _),pole_reflect hu] at hh
  exact hh

end
end Prism
