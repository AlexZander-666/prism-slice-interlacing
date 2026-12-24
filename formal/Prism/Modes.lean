import Prism.NegativeTrace
import Prism.FixedCuts
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
open Finset Complex Real

/-! The leading two terms and their common complex phase. -/
namespace Prism
noncomputable section

variable {k n : ℕ} {u D θ : ℝ}

def unitDir (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*I)
def pole (u x : ℝ) := (1 - u*unitDir x)⁻¹
def ray (k i : ℕ) : ℝ := (2*(i:ℝ)+1)*(π/k)
def wave (k : ℕ) (u : ℝ) (i : ℕ) := pole u (ray k i)

lemma dir_re (x : ℝ) : (unitDir x).re = Real.cos x := exp_ofReal_mul_I_re _
lemma dir_im (x : ℝ) : (unitDir x).im = Real.sin x := exp_ofReal_mul_I_im _
lemma dir_norm (x : ℝ) : ‖unitDir x‖ = 1 := norm_exp_ofReal_mul_I _
lemma dir_add (x y : ℝ) : unitDir (x+y) = unitDir x * unitDir y := by
  rw [unitDir, ofReal_add, add_mul, Complex.exp_add]; rfl

lemma branch_wave (hk : 0 < k) (hu : 0 < u) (i : ℕ) :
    branch (u^k) k * twist k^i = u * unitDir (ray k i) := by
  rw [branch, Real.pow_rpow_inv_natCast hu.le hk.ne', twist, mul_assoc,
    ← Complex.exp_nat_mul, ← Complex.exp_add, unitDir, ray]
  push_cast
  congr 2
  ring

lemma Sector.pole_phase (g : Sector k θ) (hu : 0 < u) :
    pole u θ = ((Real.sin (phi θ u + θ) / Real.sin θ : ℝ) : ℂ) * unitDir (phi θ u) :=
  let p := phi θ u
  have h1 : Real.sin (p+θ)*Real.cos p - Real.sin p*Real.cos (p+θ) = Real.sin θ :=
    by rw [mul_comm (Real.sin p),←Real.sin_sub, add_sub_cancel_left]
  have he : (1-u*unitDir θ) *
      (((Real.sin (p+θ)/Real.sin θ : ℝ):ℂ) * unitDir p) = 1 := by
    rw [mul_left_comm, sub_mul,one_mul, mul_assoc, mul_comm (unitDir θ), ← dir_add]
    apply Complex.ext
    · simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re, dir_re, one_re]
      rw [div_mul_eq_mul_div, div_eq_iff g.sin.ne',one_mul,mul_sub,←mul_assoc,
        mul_comm _ u,← show Real.sin p = u * Real.sin (p+θ) from g.phi_law hu]
      exact h1
    · simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, sub_im,dir_im,one_im]
      rw [show Real.sin p = u * Real.sin (p+θ) from g.phi_law hu, sub_self,mul_zero]
  inv_eq_of_mul_eq_one_right he


lemma Sector.pole_norm (g : Sector k θ) (hu : 0 < u) :
    ‖pole u θ‖ = Real.sin (phi θ u + θ)/Real.sin θ :=
  have hs := Real.sin_pos_of_pos_of_lt_pi (add_pos (phi_pos θ u) g.pos) (g.phi_bound hu)
  by rw [g.pole_phase hu, norm_mul, dir_norm, mul_one, norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos hs g.sin)]

lemma Sector.pole_pos (g : Sector k θ) (hu : 0 < u) : 0 < ‖pole u θ‖ :=
  have hs := Real.sin_pos_of_pos_of_lt_pi (add_pos (phi_pos θ u) g.pos) (g.phi_bound hu)
  (div_pos hs g.sin).trans_eq (g.pole_norm hu).symm

lemma Sector.pole_power (g : Sector k θ) (hu : 0 < u) (n : ℕ) :
    pole u θ ^ n = ((‖pole u θ‖^n : ℝ):ℂ) * unitDir (n * phi θ u) :=
  by
    rw [g.pole_norm hu, g.pole_phase hu, mul_pow,ofReal_pow, unitDir, ←Complex.exp_nat_mul,
      unitDir, ofReal_mul, ofReal_natCast, mul_assoc]

lemma Sector.pole_real (g : Sector k θ) (hu : 0 < u) (n : ℕ) :
    (pole u θ ^ n).re = ‖pole u θ‖^n * Real.cos (n * phi θ u) := by
  rw [g.pole_power hu n, mul_re,ofReal_im,zero_mul,sub_zero,ofReal_re, dir_re]

lemma Sector.pole_imag (g : Sector k θ) (hu : 0 < u) (n : ℕ) :
    (pole u θ ^ n).im = ‖pole u θ‖^n * Real.sin (n * phi θ u) := by
  rw [g.pole_power hu n, mul_im,ofReal_im,zero_mul,add_zero,ofReal_re, dir_im]

lemma Sector.pole_im_pos (g : Sector k θ) (hu : 0 < u) :
    0 < (pole u θ).im := by
  simpa only [pow_one,Nat.cast_one,one_mul] using
    (mul_pos (pow_pos (g.pole_pos hu) 1)
      (show 0 < Real.sin ((↑(1:ℕ):ℝ)*phi θ u) by
        rw [Nat.cast_one, one_mul]
        exact Real.sin_pos_of_pos_of_lt_pi (phi_pos _ _) (phi_lt_pi _ _))).trans_eq
          (g.pole_imag hu 1).symm

lemma Sector.pole_correct (g : Sector k θ) (hu : 0 < u) (n : ℕ) :
    (pole u θ ^ (n+1)).re - (pole u θ).re * (pole u θ ^ n).re =
      - (pole u θ).im * (‖pole u θ‖^n * Real.sin (n * phi θ u)) := by
  rw [pow_succ', mul_re, ← g.pole_imag hu n]
  ring

end
end Prism
