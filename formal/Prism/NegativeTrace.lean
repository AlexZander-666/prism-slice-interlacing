import Prism.Label
open Complex Real

/-! Concrete section parameterization on the negative real axis. -/
namespace Prism
noncomputable section

def branch (v : ℝ) (l : ℕ) : ℂ :=
  (v ^ ((l:ℝ)⁻¹) : ℝ) * Complex.exp ((π:ℂ) * I / l)

def twist (l : ℕ) : ℂ := Complex.exp (2 * π * I / l)

variable {v : ℝ} {l : ℕ}

lemma branch_pow (hv : 0 < v) (hl : 0 < l) : (branch v l)^l = ((-v:ℝ):ℂ) :=
  have hr : (v ^ ((l:ℝ)⁻¹) : ℝ)^l = v := Real.rpow_inv_natCast_pow hv.le hl.ne'
  have hh : (l:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  by
    rw [branch, mul_pow, ← ofReal_pow, hr, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hh,
      Complex.exp_pi_mul_I, mul_neg_one, ofReal_neg]

lemma negative_roots (hv : 0 < v) :
    Transversals ((-v:ℝ):ℂ) (branch v) twist :=
  ⟨fun _ hl ↦ branch_pow hv hl, fun _ hl ↦ Complex.isPrimitiveRoot_exp _ hl.ne',
    fun he ↦ by rw [← Complex.ofReal_one, Complex.ofReal_inj] at he; linarith⟩

theorem negative_filter {c : List ℕ} (hv : 0 < v) (hl : 0 < l)
    (hn : l < c.length) (hc : ∀ d ∈ c, 0 < d) :
    (((numerator l c).eval (-v) / (1-(-v))^c.length : ℝ) : ℂ) =
      labels (node c.length (branch v) twist) c l 0 :=
  (negative_roots hv).value hl hn hc

end
end Prism
