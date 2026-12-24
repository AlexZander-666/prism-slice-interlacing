import Prism.Conv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
open Filter Finset Topology Complex

/-! The exact complex projection in G1. -/
namespace Prism
noncomputable section

variable {p : ℕ → ℝ} {k r : ℕ} {z : ℂ} {x : ℝ}

def mode (k : ℕ) (z : ℂ) (p : ℕ → ℝ) : ℂ :=
  ∑ i ∈ range k, z⁻¹^i * (p i : ℂ)

lemma mode_spike (hr : r < k) (z : ℂ) :
    mode k z (spike k r) = z⁻¹^r :=
  have hoff : ∀ i ∈ range k, i ≠ r → z⁻¹^i * (spike k r i : ℂ) = 0 :=
    fun i hi hne ↦ by
      rw [spike, Nat.mod_eq_of_lt (mem_range.mp hi), if_neg hne, ofReal_zero, mul_zero]
  by rw [mode, sum_eq_single_of_mem r (mem_range.mpr hr) hoff, spike,
    Nat.mod_eq_of_lt hr, if_pos rfl, Nat.div_eq_of_lt hr, pow_zero, ofReal_one, mul_one]

lemma AntiP.mode_shift (hp : AntiP k p) (hk : 0 < k) (hz : z^k = -1) :
    mode k z (fun i ↦ p (i+1)) = z * mode k z p :=
  have he : z⁻¹^k = -1 := by rw [inv_pow, hz, inv_neg, inv_one]
  have hn : z ≠ 0 := fun h ↦ by rw [h, zero_pow hk.ne'] at hz; norm_num at hz
  have h0 : z⁻¹^k * (p k : ℂ) = z⁻¹^0 * (p 0 : ℂ) := by
    rw [he, show p k = -p 0 by simpa using hp 0, ofReal_neg, pow_zero, neg_mul_neg]
  have h1 : ∀ i : ℕ, z⁻¹^i * (p (i+1) : ℂ) = z * (z⁻¹^(i+1) * (p (i+1) : ℂ)) :=
    fun i ↦ by rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  have hs := sum_range_succ' (fun i ↦ z⁻¹^i * (p i : ℂ)) k
  have hs' : (∑ i ∈ range k, z⁻¹^(i+1) * (p (i+1) : ℂ)) = mode k z p := by
    rw [sum_range_succ, h0] at hs
    exact (add_right_cancel hs).symm
  by simp only [mode, h1, ← mul_sum, hs']


lemma AntiP.poly_mode (hp : AntiP k p) (hk : 0 < k) (hz : z^k = -1) (s : ℝ) (n : ℕ) :
    mode k z (rotPoly p s n) = (1+s*z)^n * mode k z p :=
  Nat.rec (motive := fun m ↦ mode k z (rotPoly p s m) = (1+s*z)^m * mode k z p)
    (by simp [mode, rotPoly]) (fun m hm ↦
      have he : mode k z (rotPoly p s (m+1)) = mode k z (rotPoly p s m) +
          s * mode k z (fun i ↦ rotPoly p s m (i+1)) := by
        simp only [rotPoly_succ, mode, ofReal_add, ofReal_mul, mul_add, sum_add_distrib,
          mul_left_comm _ (s : ℂ), ← mul_sum]
      by rw [he, (hp.poly s m).mode_shift hk hz, hm, pow_succ]; ring) n

lemma AntiP.sum_mode (hp : AntiP k p) (hb : ∀ i, |p i| ≤ 1) (hk : 0 < k)
    (hz : z^k = -1) (hx : 0 ≤ x) :
    mode k z (rotSum p x) = exp (x*z) * mode k z p :=
  have ht : Tendsto (fun n : ℕ ↦ mode k z (rotPoly p (x/n) n)) atTop
      (𝓝 (mode k z (rotSum p x))) :=
    tendsto_finsetSum (range k) fun i _ ↦ tendsto_const_nhds.mul
      (continuous_ofReal.continuousAt.tendsto.comp (rotPoly_tendsto hb hx i))
  have he : ∀ n : ℕ, mode k z (rotPoly p (x/n) n) = (1+x*z/n)^n * mode k z p :=
    fun n ↦ by rw [hp.poly_mode hk hz, ofReal_div, ofReal_natCast, div_mul_eq_mul_div]
  tendsto_nhds_unique ht (((tendsto_one_add_div_pow_exp (x*z)).mul
    (tendsto_const_nhds (x := mode k z p))).congr fun n ↦ (he n).symm)


theorem cyclic_mode {θ : ℝ} (hk : (k : ℝ)*θ = Real.pi) (hr : r < k) (hx : 0 ≤ x) :
    mode k (exp (θ*I)) (rotSum (spike k r) x) =
      exp (x * exp (θ*I) - r*(θ*I)) :=
  have he : exp (θ * I)^k = -1 := by
    rw [← exp_nat_mul, ← mul_assoc, ← ofReal_natCast, ← ofReal_mul, hk, exp_pi_mul_I]
  by
    rw [(spike_anti (Nat.zero_le r |>.trans_lt hr) r).sum_mode (spike_le _ _)
      (Nat.zero_le r |>.trans_lt hr) he hx, mode_spike hr,
      inv_pow, ← exp_nat_mul, ← exp_neg, ← exp_add, sub_eq_add_neg]

end
end Prism

