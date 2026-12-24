import Prism.LogMove
open Metric Real Finset
namespace Prism
noncomputable section
variable {x y R M r : ℝ} {k n i m c : ℕ} {t a b w u z : ℂ}

lemma norm_shift_real (h : 0 ≤ x) (hz : ‖z-x‖ ≤ x/50) :
    x/2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2*x := by
  have hh := norm_sub_norm_le z (x:ℂ)
  have he := norm_sub_norm_le (x:ℂ) z
  rw [norm_sub_rev] at he
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h] at he hh
  exact ⟨by linarith only [he,hz,h],by linarith only [hh,hz,h]⟩

lemma near_quot (ha : 0 ≤ x) (hb : 0 < y) (hz : ‖z-x‖ ≤ x/50)
    (hw : ‖w-y‖ ≤ y/50) : ‖z/w-((x/y:ℝ):ℂ)‖ ≤ (x/y)/10 := by
  have hh := (norm_shift_real hb.le hw).1
  have hp : 0 < ‖w‖ := by linarith only [hh,hb]
  have hw0 := norm_pos_iff.mp hp
  have hy0 : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have he : z/w-((x/y:ℝ):ℂ) = ((z-x)*y-x*(w-y))/(w*y) := by
    rw [Complex.ofReal_div]
    field_simp
    ring
  rw [he,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,
    div_le_iff₀ (by positivity),show x/y/10 * (‖w‖*y) = x * ‖w‖ /10 by field_simp]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hb,abs_of_nonneg ha]
  linarith only [mul_le_mul_of_nonneg_right hz hb.le,
    mul_le_mul_of_nonneg_left hw ha,mul_le_mul_of_nonneg_left hh ha,mul_nonneg ha hb.le]

structure Sliver (x y : ℝ) (w : ℂ) : Prop where
  huge : Huge x
  start : 0 ≤ y
  last : y*quarter x ≤ x
  gap : ‖w-y‖ ≤ 1/1000

lemma Sliver.high (s : Sliver x y w) : 10^12*y ≤ x := by
  linarith only [s.last,mul_le_mul_of_nonneg_left s.huge.quarter_big s.start,s.start]

lemma Sliver.norm (s : Sliver x y w) : ‖w‖ ≤ x/10^6 := by
  have he := norm_sub_norm_le w (y:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg s.start] at he
  linarith only [he,s.gap,s.high,s.huge.hi]

lemma Sliver.real (h : Huge x) (hy : 0 ≤ y) (hl : y*quarter x ≤ x) : Sliver x y y :=
  ⟨h,hy,hl,by rw [sub_self,norm_zero];norm_num⟩

lemma Sliver.step (s : Sliver x y w) : quarter x * (1+y) ≤ 2*x :=
  by linarith only [s.last,s.huge.quarter_le]

end
end Prism

