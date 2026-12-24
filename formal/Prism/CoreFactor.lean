import Prism.DiskPair
open Metric Real Finset
namespace Prism
noncomputable section
variable {x y R M r : ℝ} {k n j s c i : ℕ} {z a b t w u : ℂ} {Z U : ℂ × ℂ} {v l : List ℕ}


def zoom (k : ℕ) (s : ℂ) := (1-s/k)⁻¹
def zoomLog (k : ℕ) (s : ℂ) := -Complex.log (1-s/k)
def coreJ (k : ℕ) (b s : ℂ) :=
  zoomLog k s + (softLog (zoom k s*b)-softLog b)
def coreSheet (k n : ℕ) (b t : ℂ) (Z : ℂ × ℂ) :=
  zoomLog k Z.1 - zoom k Z.1*b*Z.2 - ((n:ℂ)+t)*coreJ k b Z.1

lemma zoom_origin (k : ℕ) : zoom k 0 = 1 := by simp [zoom]
lemma zoomLog_origin (k : ℕ) : zoomLog k 0 = 0 := by simp [zoomLog]
lemma coreSheet_origin (k n : ℕ) (b t : ℂ) : coreSheet k n b t 0 = 0 := by
  simp [coreSheet,coreJ,zoom_origin,zoomLog_origin]

lemma coreR_small (hk : 0 < (k:ℝ)) (hz : ‖z‖ < coreR k) :
    ‖z/k‖ ≤ 1/100 := by
  rw [norm_div, Complex.norm_natCast,div_le_iff₀ hk]
  unfold coreR at hz
  linarith only [hz,hk]

lemma zoom_slit (hk : 0 < (k:ℝ)) (hz : ‖z‖ < coreR k) :
    1-z/k ∈ Complex.slitPlane :=
  one_sub_slit ((coreR_small hk hz).trans_lt (by norm_num))

lemma zoom_nonzero (hk : 0 < (k:ℝ)) (hz : ‖z‖ < coreR k) :
    1-z/k ≠ 0 := Complex.slitPlane_ne_zero (zoom_slit hk hz)

lemma zoom_bounded (hk : 0 < (k:ℝ)) (hz : ‖z‖ < coreR k) : ‖zoom k z‖ ≤ 2 := by
  have he : 1/2 ≤ ‖1-z/k‖ := le_trans
    (by linarith only [coreR_small hk hz]) (one_sub_norm _)
  rw [zoom,norm_inv,←one_div]
  exact (one_div_le_one_div_of_le (by norm_num) he).trans (by norm_num)

lemma zoom_soft (hk : 0 < (k:ℝ)) (hz : ‖z‖ < coreR k) (hb : ‖b‖ ≤ 1/1000) :
    ‖zoom k z*b‖ ≤ 1/100 := by
  rw [norm_mul]
  exact (mul_le_mul (zoom_bounded hk hz) hb (norm_nonneg _) (by norm_num)).trans (by norm_num)

lemma zoom_exp (hk : 0 < (k:ℝ)) (hz : ‖z‖ < coreR k) :
    Complex.exp (zoomLog k z) = zoom k z := by
  rw [zoomLog, Complex.exp_neg,Complex.exp_log (zoom_nonzero hk hz), zoom]

lemma zoom_step (hk : 0 < (k:ℝ)) (hz : ‖z‖ < coreR k) (hz1 : ‖z+1‖ < coreR k) :
    ‖zoom k (z+1)-zoom k z‖ ≤ 4/k := by
  have ha := zoom_nonzero hk hz
  have hb := zoom_nonzero hk hz1
  have he : zoom k (z+1)-zoom k z = zoom k (z+1)*zoom k z/k := by
    unfold zoom
    rw [inv_sub_inv' hb ha]
    ring
  rw [he,norm_div,norm_mul,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ hk.le
  exact (mul_le_mul (zoom_bounded hk hz1) (zoom_bounded hk hz)
    (norm_nonneg _) (by norm_num)).trans (by norm_num)


end
end Prism

