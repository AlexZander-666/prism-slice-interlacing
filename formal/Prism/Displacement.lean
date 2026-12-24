import Prism.OneLabel
open Real Finset

/-! Bounds in units of the actual transverse displacement. -/
namespace Prism
noncomputable section

variable {k l i : ℕ} {u w θ β q : ℝ}

lemma Sector.sine_lower (g : Sector k θ) : 2 ≤ k * Real.sin θ :=
  have hh := mul_le_mul_of_nonneg_left (mul_le_sin g.pos.le g.half)
    (Nat.cast_nonneg (α:=ℝ) k)
  by
    rw [mul_left_comm, g.total, div_mul_cancel₀ _ pi_pos.ne'] at hh
    exact hh

lemma pole_im_formula (u θ : ℝ) :
    (pole u θ).im = u * sin θ * ‖pole u θ‖^2 := by
  rw [pole, Complex.inv_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, dir_im, zero_mul,add_zero,zero_sub,neg_neg,
    norm_inv,inv_pow,Complex.normSq_eq_norm_sq,div_eq_mul_inv]

lemma Sector.pole_floor (g : Sector k θ) (hu : 0 < u) :
    1 ≤ (1+u) * ‖pole u θ‖ :=
  have h : 0 < ‖(1:ℂ)-u*unitDir θ‖ := by
    simpa only [pole,norm_inv,inv_pos] using g.pole_pos hu
  have hl := norm_sub_le (1:ℂ) (u*unitDir θ)
  by
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,dir_norm,mul_one] at hl
    rw [pole,norm_inv,← div_eq_mul_inv, one_le_div h]
    exact hl

lemma Sector.pole_price (g : Sector k θ) (hu : 0 < u) (hq : 0 ≤ q) (h1 : q ≤ 1)
    (hq' : q ≤ u) : q * ‖pole u θ‖ ≤ k * (pole u θ).im :=
  have ht := mul_le_mul_of_nonneg_left (g.pole_floor hu) hq
  have hh : q*(1+u) ≤ 2*u := by
    linarith only [hq',mul_le_mul_of_nonneg_right h1 hu.le]
  have hr : q ≤ k * (u * Real.sin θ) * ‖pole u θ‖ := by
    have h2 := mul_le_mul_of_nonneg_left g.sine_lower hu.le
    have h3 := mul_le_mul_of_nonneg_right (hh.trans ((mul_comm (2:ℝ) u).trans_le h2)) (g.pole_pos hu).le
    linarith only [h3,ht]
  by
    rw [pole_im_formula,sq]
    linarith only [mul_le_mul_of_nonneg_right hr (g.pole_pos hu).le]

lemma Sector.touched (g : Sector k θ) (hu : 0 < u) (n : ℕ) :
    penalty k n u * ‖pole u θ‖ ≤ discount k n u * k * (pole u θ).im := by
  have hh := g.pole_price hu (near_pos hu).le (near_le hu) (min_le_left _ _)
  rw [penalty,mul_comm (near u),mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (exp_pos _).le


lemma pole_one (hu : 0 < u) (h1 : u < 1) (θ : ℝ) :
    ‖pole u θ - 1‖ = u * ‖pole u θ‖ :=
  have hu' : ‖(u:ℂ)*unitDir θ‖ = u := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,dir_norm,mul_one]
  have hx : (1:ℂ)-u*unitDir θ ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ h1.ne (by rw [← hu',← h,norm_one]))
  have he : pole u θ - 1 = (u:ℂ)*unitDir θ * pole u θ := by
    rw [sub_eq_iff_eq_add',← sub_eq_iff_eq_add,← one_sub_mul,pole,mul_inv_cancel₀ hx]
  by rw [he,norm_mul,hu']

lemma realgap (z : ℂ) (a : ℝ) :
    ‖(a:ℂ)-z.re‖ ≤ ‖(a:ℂ)-z‖ := by
  rw [← Complex.ofReal_sub,Complex.norm_real, Real.norm_eq_abs]
  simpa only [Complex.sub_re,Complex.ofReal_re] using Complex.abs_re_le_norm ((a:ℂ)-z)

lemma Sector.shared (g : Sector k θ) (hu : 0 < u) (hw : 0 < w)
    (hw' : u < 1 → w ≤ u) (he : ‖pole w β‖ ≤ ‖pole u θ‖) :
    ‖pole w β - (pole u θ).re‖ ≤ 2*k*(pole u θ).im :=
  if h1 : u < 1 then
    have ht := norm_sub_le_norm_sub_add_norm_sub (pole w β) 1 ((pole u θ).re:ℂ)
    have hx : ‖(1:ℂ)-(pole u θ).re‖ ≤ u*‖pole u θ‖ := by
      rw [← pole_one hu h1 θ,norm_sub_rev (pole u θ) 1]
      simpa only [Complex.ofReal_one] using realgap (pole u θ) 1
    have hy := mul_le_mul (hw' h1) he (norm_nonneg _) hu.le
    have hz := g.pole_price hu hu.le h1.le le_rfl
    by
      rw [pole_one hw ((hw' h1).trans_lt h1)] at ht
      linarith only [ht,hx,hy,hz]
  else
    have hx := norm_sub_le (pole w β) ((pole u θ).re:ℂ)
    have hy := g.pole_price hu zero_le_one le_rfl (le_of_not_gt h1)
    by
      rw [Complex.norm_real,Real.norm_eq_abs] at hx
      linarith only [hx,he,hy,Complex.abs_re_le_norm (pole u θ)]

end
end Prism
