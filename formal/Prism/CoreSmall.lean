import Prism.CoreAnalytic
open Metric Real Finset
namespace Prism
noncomputable section
variable {x y R M r : ℝ} {k n j s c i : ℕ} {z a b t w u : ℂ} {Z U : ℂ × ℂ} {v l : List ℕ}

lemma core_marker (hk : 0 < (k:ℝ)) (hz : ‖z‖ < coreR k) (hz1 : ‖z+1‖ < coreR k)
    (hb : ‖b‖ ≤ 1/1000) (hw : ‖w‖ ≤ coreR k) (hu : ‖u‖ ≤ 1) :
    ‖zoom k (z+1)*b*(w+u)-zoom k z*b*w‖ ≤ 1 := by
  rw [show zoom k (z+1)*b*(w+u)-zoom k z*b*w =
    (zoom k (z+1)-zoom k z)*w*b + zoom k (z+1)*b*u by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul]
  have he : 4/(k:ℝ)*coreR k = 4/10^4 := by rw [coreR];field_simp
  have ht := mul_le_mul (zoom_step hk hz hz1) hw (norm_nonneg _) (by positivity)
  rw [he] at ht
  linarith only [mul_le_mul ht hb (norm_nonneg _) (by norm_num),
    mul_le_mul (zoom_soft hk hz1 hb) hu (norm_nonneg _) (by norm_num)]

lemma core_tilted (hk : 0 < (k:ℝ)) (hz : ‖z‖ < coreR k) (hz1 : ‖z+1‖ < coreR k)
    (hb : ‖b‖ ≤ 1/1000) (ht : ‖t‖ ≤ coreR k) :
    ‖t*(coreJ k b (z+1)-coreJ k b z)‖ ≤ 1 := by
  rw [norm_mul]
  apply (mul_le_mul ht (coreJ_step hk hz hz1 hb).2 (norm_nonneg _) ((norm_nonneg _).trans ht)).trans
  unfold coreR
  field_simp
  norm_num

lemma zoomLog_cost (hk : 0 < (k:ℝ)) (hz : ‖z‖ < coreR k) (hz1 : ‖z+1‖ < coreR k) :
    (zoomLog k (z+1)-zoomLog k z).re ≤ 2 := by
  have he := (Complex.re_le_norm _).trans (zoomLog_step hk hz hz1)
  rw [Complex.sub_re,Complex.ofReal_re] at he
  have hn : 1 ≤ (k:ℝ) := by exact_mod_cast Nat.cast_pos (α:=ℝ) |>.mp hk
  linarith only [he, (one_div_le_one_div_of_le zero_lt_one hn)]

lemma coreJ_cost (g : Frame x k n) (hz : ‖z‖ < coreR k) (hz1 : ‖z+1‖ < coreR k)
    (hb : ‖b‖ ≤ 1/1000) :
    9/10*x ≤ ((n:ℂ)*(coreJ k b (z+1)-coreJ k b z)).re := by
  rw [Complex.mul_re,Complex.natCast_im,zero_mul,sub_zero,Complex.natCast_re]
  have hh := mul_le_mul_of_nonneg_left (coreJ_step g.positive hz hz1 hb).1
    (Nat.cast_nonneg (α:=ℝ) n)
  apply le_trans _ hh
  rw [g.multiple]
  have hk := g.positive
  exact le_of_eq (by field_simp)


end
end Prism

