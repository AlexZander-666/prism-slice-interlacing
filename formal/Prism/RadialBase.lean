import Prism.Modes
open Real

/-! Two radial estimates for the loss of a nonempty label. -/
namespace Prism
noncomputable section

variable {k l : ℕ} {v w θ β h δ x : ℝ}

def distSq (v θ : ℝ) := 1 - 2*v*cos θ + v^2
def smaller (k l : ℕ) (v : ℝ) : ℝ := (v^k : ℝ) ^ ((l:ℝ)⁻¹)
def loss (k l : ℕ) := 1 - (l:ℝ)/k

lemma smaller_rpow (hv : 0 < v) (k l : ℕ) :
    smaller k l v = v ^ ((k:ℝ)/l) := by
  rw [smaller,← Real.rpow_natCast_mul hv.le, div_eq_mul_inv]

lemma dist_unit (v θ : ℝ) : ‖(1:ℂ) - v*unitDir θ‖^2 = distSq v θ := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,dir_re,dir_im]
  unfold distSq
  linarith only [congrArg (fun a ↦ v^2*a) (Real.sin_sq_add_cos_sq θ)]

lemma dist_pos (hv : 0 < v) (hθ : 0 < θ) (hh : θ ≤ π) : 0 < distSq v θ :=
  have ht := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hh hθ
  have hc : 0 < 1 - cos θ := sub_pos.mpr (by simpa using ht)
  by unfold distSq; linarith only [mul_pos hv hc, sq_nonneg (1-v)]

lemma dist_le_one (hv : 0 < v) (h1 : v ≤ 1) (hc : 1/2 ≤ cos θ) :
    distSq v θ ≤ 1 := by
  unfold distSq
  linarith only [mul_le_mul_of_nonneg_left h1 hv.le, mul_le_mul_of_nonneg_left hc hv.le]

lemma dist_upper (hv : 0 < v) (h1 : v ≤ 1) (θ : ℝ) :
    distSq v θ ≤ (1-v)^2 + θ^2 := by
  unfold distSq
  linarith only [mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=θ)) hv.le,
    mul_le_mul_of_nonneg_right h1 (sq_nonneg θ)]

lemma log_sandwich (hv : 0 < v) (hw : 0 < w) :
    w*(log v - log w) ≤ v-w :=
  have he := log_le_sub_one_of_pos (div_pos hv hw)
  by
    rw [log_div hv.ne' hw.ne'] at he
    have h := mul_le_mul_of_nonneg_left he hw.le
    rw [mul_sub w (v/w), mul_div_cancel₀ _ hw.ne', mul_one] at h
    exact h


lemma radial_shift (hv : 0 < v) (h1 : v ≤ 1) (hh : 0 ≤ h) (he : (1+h)*δ = h)
    (hw : w = v^(1+h)) :
    0 < w ∧ w ≤ v ∧ v*δ*(1-v) ≤ v-w ∧ v-w ≤ h*(1-v) :=
  have hp := (Real.rpow_pos_of_pos hv (1+h)).trans_eq hw.symm
  have hle : w ≤ v := hw.trans_le (Real.rpow_le_self_of_le_one hv.le h1 (by linarith))
  have hs : log w = (1+h)*log v := by rw [hw,log_rpow hv]
  have hlow : w*h*(1-v) ≤ v-w := by
    have hb := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hv) (mul_nonneg hp.le hh)
    have ha := log_sandwich hv hp
    rw [hs] at ha
    linarith only [hb,ha]
  have ht : v*δ*(1-v) ≤ v-w := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+h by positivity)
    have hf := mul_nonneg (mul_nonneg hh hv.le) (sub_nonneg.mpr hle)
    linarith only [hlow,hf,congrArg (fun a ↦ v*a*(1-v)) he]
  have hu : v-w ≤ h*(1-v) := by
    have ha := log_sandwich hp hv
    have hb := mul_le_mul_of_nonneg_left (log_sandwich zero_lt_one hv) hh
    rw [hs] at ha
    rw [log_one] at hb
    linarith only [ha,hb]
  ⟨hp,hle,ht,hu⟩

lemma cos_quarter (hθ : 0 ≤ θ) (hh : θ ≤ π/4) : 7/10 ≤ cos θ :=
  have hs := cos_le_cos_of_nonneg_of_le_pi hθ (by linarith [pi_pos] : π/4 ≤ π) hh
  by
    rw [cos_pi_div_four] at hs
    nlinarith only [hs, sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sqrt_nonneg (2:ℝ)]

lemma sin_quarter (hθ : 0 < θ) (hh : θ ≤ π/4) : 5/6*θ ≤ sin θ :=
  have h1 : θ ≤ 1 := by linarith only [hh, pi_le_four]
  have h2 := pow_le_pow_left₀ hθ.le h1 2
  by linarith only [mul_le_mul_of_nonneg_left h2 hθ.le, sin_gt_sub_cube hθ]

lemma cos_gap (hθ : 0 < θ) (hh : θ ≤ π/4) (hβ : β ≤ π/2) (hb : θ < β) :
    25/36 * θ * (β-θ) ≤ cos θ - cos β :=
  have h1 := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π/2) ≤ θ)
    (by linarith only [hb,hβ] : (θ+β)/2 ≤ π/2) (by linarith only [hb])
  have h2 := sin_quarter (by linarith only [hb] : 0 < (β-θ)/2) (by linarith only [hθ,hβ])
  have h3 := (sin_quarter hθ hh).trans h1
  have hp := mul_le_mul h3 h2 (by have := sub_pos.mpr hb; positivity)
    (le_trans (by positivity) h3)
  by
    rw [cos_sub_cos,show (θ-β)/2 = -((β-θ)/2) by ring, sin_neg]
    linarith only [hp]

end
end Prism
