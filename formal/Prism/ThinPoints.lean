import Prism.Thin
open Metric Real Finset
namespace Prism
noncomputable section
variable {x u y r B D : ℝ} {k n m l j s i p : ℕ} {v w c : List ℕ} {inv : Bool}
variable {N : ℕ} {P Q z t : ℂ}

lemma Thin.center_small (g : Thin k n u) : |center u| ≤ 1/10^20 := by
  have hh : |center u| = -log (near u) := by
    rcases le_total u 1 with h|h
    · rw [near_left g.pos h,center,abs_of_nonneg (neg_nonneg.mpr (log_nonpos g.pos.le h))]
    · rw [near_right g.pos h,center,abs_neg,abs_of_nonneg (log_nonneg h),log_inv,neg_neg]
  have hl := log_sandwich zero_lt_one (near_pos g.pos)
  rw [log_one,zero_sub,←hh] at hl
  linarith only [hl,g.narrow,mul_le_mul_of_nonneg_right g.slow.1.le (abs_nonneg (center u))]

lemma Thin.center_mem (g : Thin k n u) : ‖(center u:ℂ)‖ ≤ 1/2000 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact g.center_small.trans (by norm_num)

lemma Thin.ray_price (g : Thin k n u) (i : ℕ) :
    ‖rayB k u i-(center u:ℂ)‖ ≤ 4*oddR i/k := by
  have hk := g.kp
  have hr := zero_lt_one.trans_le (oddR_pos i)
  have hp := Real.pi_pos
  rw [rayB,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  change |oddR i*(π/k)| ≤ _
  rw [abs_of_pos (by positivity),←mul_div_assoc,mul_comm (oddR i)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right pi_lt_four.le hr.le) hk.le

lemma Thin.ray_mem (g : Thin k n u) (hi : i < band k) : ‖rayB k u i‖ ≤ 1/2000 := by
  have he : (2*(i:ℝ)+1)*10^5 ≤ 2*k := by
    exact_mod_cast (by have := band_fit k;omega : (2*i+1)*10^5 ≤ 2*k)
  have hh : 4*oddR i/k ≤ 1/10^4 := by
    rw [oddR,div_le_div_iff₀ g.kp (by norm_num)]
    linarith only [he,g.big]
  have hu := (norm_sub_norm_le _ _).trans ((g.ray_price i).trans hh)
  rw [Complex.norm_real, Real.norm_eq_abs] at hu
  linarith only [hu,g.center_small]

lemma Thin.ray_small (g : Thin k n u) : ‖rayB k u 0‖ ≤ 1/10^19 := by
  have ht := g.ray_price 0
  simp only [oddR,Nat.cast_zero,mul_zero,zero_add,mul_one] at ht
  have hu := (norm_sub_norm_le _ _).trans ht
  rw [Complex.norm_real,Real.norm_eq_abs] at hu
  have he : (4:ℝ)/k ≤ 1/10^20 := (div_le_div_iff₀ g.kp (by norm_num)).mpr
    (by linarith only [g.big])
  linarith only [hu,he,g.center_small]

lemma rayB_exp (hu : 0 < u) (k i : ℕ) :
    Complex.exp (-(rayB k u i)) = u * unitDir (ray k i) := by
  rw [rayB,center,Complex.ofReal_neg,show -(-(↑(log u):ℂ) - (ray k i:ℂ)*Complex.I) =
    ↑(log u)+(ray k i:ℂ)*Complex.I by ring,Complex.exp_add,←Complex.ofReal_exp,exp_log hu]
  rfl


end
end Prism

