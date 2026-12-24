import Prism.Fourier
import Prism.Projection
open Finset Complex

/-! The real and imaginary scalar identities at the shifted phase. -/
namespace Prism
noncomputable section

variable {k r : ℕ} {θ h y : ℝ}

def turnSum (k : ℕ) (a : ℕ → ℝ) (θ η : ℝ) : ℂ :=
  ∑ i ∈ range k, exp (↑(η-(i : ℝ)*θ) * I) * a i

lemma turnSum_mode (k : ℕ) (a : ℕ → ℝ) (θ η : ℝ) :
    turnSum k a θ η = exp (η * I) * mode k (exp (θ*I)) a :=
  have he : ∀ i : ℕ, exp (↑(η-(i : ℝ)*θ) * I) = exp (η*I) * (exp (θ*I))⁻¹^i :=
    fun i ↦ by rw [ofReal_sub, ofReal_mul, ofReal_natCast, sub_mul, mul_assoc,
      exp_sub, exp_nat_mul, inv_pow, div_eq_mul_inv]
  by simp only [turnSum, he, mode, mul_sum, mul_assoc]

lemma turnSum_project (hk : (k : ℝ)*θ = Real.pi) (hr : r < k) (hy : h ≤ y) :
    turnSum k (rotSum (spike k r) (y-h)) θ (h*Real.sin θ) =
      exp ((↑(h*Real.sin θ) : ℂ)*I + (↑(y-h)*exp (θ*I) - r*(θ*I))) := by
  rw [turnSum_mode, cyclic_mode hk hr (sub_nonneg.mpr hy), exp_add]


lemma turnSum_mass (hk : (k : ℝ)*θ = Real.pi) (hr : r < k) (hy : h ≤ y)
    (ht : 0 ≤ Real.cos θ) :
    1 ≤ ∑ i ∈ range k, |rotSum (spike k r) (y-h) i| :=
  have hg : 1 ≤ ‖turnSum k (rotSum (spike k r) (y-h)) θ (h*Real.sin θ)‖ := by
    rw [turnSum_project hk hr hy, norm_exp, Real.one_le_exp_iff]
    simpa only [add_re, sub_re, re_ofReal_mul, ← ofReal_natCast, I_re,
      exp_ofReal_mul_I_re, mul_zero, zero_add, sub_zero] using
      mul_nonneg (sub_nonneg.mpr hy) ht
  hg.trans (by
    simpa only [turnSum, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs] using norm_sum_le (range k) (fun i ↦
        exp (↑(h*Real.sin θ - (i : ℝ)*θ) * I) * rotSum (spike k r) (y-h) i))


lemma turnSum_re (a : ℕ → ℝ) (k : ℕ) (θ η : ℝ) :
    (turnSum k a θ η).re = ∑ i ∈ range k, Real.cos (η-i*θ)*a i := by
  simp only [turnSum, re_sum, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
    exp_ofReal_mul_I_re]

lemma turnSum_im (a : ℕ → ℝ) (k : ℕ) (θ η : ℝ) :
    (turnSum k a θ η).im = ∑ i ∈ range k, Real.sin (η-i*θ)*a i := by
  simp only [turnSum, im_sum, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add,
    exp_ofReal_mul_I_im]


lemma turnSum_phase (hk : (k : ℝ)*θ = Real.pi) (hr : r < k) (hy : h ≤ y) :
    (turnSum k (rotSum (spike k r) (y-h)) θ (h*Real.sin θ)).im =
      Real.exp ((y-h)*Real.cos θ) * Real.sin (y*Real.sin θ - r*θ) := by
  rw [turnSum_project hk hr hy, exp_im]
  simp only [add_re, sub_re, add_im, sub_im, re_ofReal_mul, im_ofReal_mul, ← ofReal_natCast,
    I_re, I_im, mul_zero, zero_add, sub_zero, mul_one, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im, sub_mul, ← add_sub_assoc, add_sub_cancel_left]


lemma turnSum_real (hk : (k : ℝ)*θ = Real.pi) (hr : r < k) (hy : h ≤ y) :
    (turnSum k (rotSum (spike k r) (y-h)) θ (h*Real.sin θ)).re =
      Real.exp ((y-h)*Real.cos θ) * Real.cos (y*Real.sin θ - r*θ) := by
  rw [turnSum_project hk hr hy, exp_re]
  simp only [add_re, sub_re, add_im, sub_im, re_ofReal_mul, im_ofReal_mul, ← ofReal_natCast,
    I_re, I_im, mul_zero, zero_add, sub_zero, mul_one, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im, sub_mul, ← add_sub_assoc, add_sub_cancel_left]

end
end Prism

