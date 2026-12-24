import Prism.OmitSum
open Metric Real Finset
namespace Prism
noncomputable section
variable {x u y r B D : ℝ} {k n m l j s i p : ℕ} {v w c : List ℕ} {inv : Bool}
variable {N : ℕ} {P Q z t : ℂ}

variable {b : ℂ}

lemma soft_den (z : ℂ) : soft z*z = 1-Complex.exp (-z) := by
  by_cases h : z = 0
  · simp [h]
  rw [soft_eq h,div_mul_cancel₀ _ h]

lemma soft_dilate (hb : ‖b‖ ≤ 1/1000) (z : ℂ) :
    (1-Complex.exp (-(z*b)))⁻¹ =
      (1-Complex.exp (-b))⁻¹ / (z*(soft (z*b)/soft b)) := by
  have hp := Complex.slitPlane_ne_zero (soft_slit (hb.trans (by norm_num)))
  rw [←soft_den,←soft_den,div_eq_mul_inv,←mul_inv]
  congr 1
  field_simp

lemma zoom_ratio (hs : s < k) :
    zoom k s = ((k:ℝ)/↑(k-s:ℕ):ℝ) := by
  have hh : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [zoom,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,
    Nat.cast_sub hs.le,show (1:ℂ)-s/k=((k:ℂ)-s)/k by field_simp,inv_div]

lemma rayB_expand (hu : 0 < u) (hs : s < k) (i : ℕ) :
    Complex.exp (-(zoom k s * rayB k u i)) =
      smaller k (k-s) u * unitDir (ray (k-s) i) := by
  have hk : (k:ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < k)).ne'
  have hl : 0 < (↑(k-s:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hh : (k:ℝ)/↑(k-s:ℕ)*ray k i = ray (k-s) i := by
    rw [ray,ray]; field_simp
  have he : -(zoom k s * rayB k u i) =
      (↑(log u*(k/↑(k-s:ℕ)):ℝ):ℂ) + ↑(ray (k-s) i)*Complex.I := by
    rw [zoom_ratio hs,rayB,center,Complex.ofReal_neg,← hh,Complex.ofReal_mul,Complex.ofReal_mul]
    ring
  rw [he,Complex.exp_add,←Complex.ofReal_exp,smaller_rpow hu, Real.rpow_def_of_pos hu]
  rfl

lemma wave_zoom (hu : 0 < u) (hs : s < k) (hb : ‖rayB k u i‖ ≤ 1/1000) :
    wave (k-s) (smaller k (k-s) u) i =
      wave k u i / (zoom k s * (soft (zoom k s*rayB k u i) / soft (rayB k u i))) := by
  have hh := soft_dilate hb (zoom k s)
  rw [rayB_expand hu hs,rayB_exp hu] at hh
  exact hh


end
end Prism

