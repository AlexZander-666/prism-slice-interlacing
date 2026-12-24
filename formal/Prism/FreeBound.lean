import Prism.InnerRays
open Real Finset

/-! Control of the free contribution to the two sums. -/
namespace Prism
noncomputable section

variable {k n : ℕ} {u S E : ℝ}

lemma free_norm_control {f : ℕ → ℂ} (hk : 0 < k)
    (h : 4 * ∑ i ∈ Ico 1 (k-1), ‖f i‖ ≤ S) :
    4*k*‖(∑ i ∈ Ico 1 (k-1), f i)/k‖ ≤ S :=
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  by
    rw [norm_div, Complex.norm_natCast, mul_assoc, mul_div_cancel₀ _ hp.ne']
    exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 4)).trans h

lemma free_const_control {f : ℕ → ℂ} (hk : 0 < k) (he : 0 ≤ E)
    (hh : ∀ i ∈ Ico 1 (k-1), ‖f i‖ ≤ E) (ht : 4*k*E ≤ S) :
    4*k*‖(∑ i ∈ Ico 1 (k-1), f i)/k‖ ≤ S :=
  have hc : (↑(#(Ico 1 (k-1))) : ℝ) ≤ k := Nat.cast_le.mpr (by rw [Nat.card_Ico]; omega)
  have hn := sum_le_sum hh
  have hl := mul_le_mul_of_nonneg_right hc he
  free_norm_control hk (by rw [sum_const,nsmul_eq_mul] at hn; linarith only [hn,ht,hl])

theorem fixed_free (hk : 3 ≤ k) (hu : 0 < u) (hd : 8*k^2*fixedDecay k n u ≤ 1) :
    SmallFree k n u :=
  have h0 : 0 < k := by omega
  have h1 : (3:ℝ) ≤ k := by exact_mod_cast hk
  have g := sector_level (by omega : 2 ≤ k)
  have hb := g.pole_im_pos hu
  have he : 0 < fixedDecay k n u := Real.exp_pos _
  have hl : 4*k*fixedDecay k n u ≤ 1 := by
    have h2 : 4*(k:ℝ) ≤ 8*k^2 := by nlinarith only [h1]
    exact (mul_le_mul_of_nonneg_right h2 he.le).trans hd
  have hr : 4*k*‖freeTail k n u‖ ≤ ‖pole u (π/k)‖^n :=
    free_const_control h0 (by positivity : 0 ≤ ‖pole u (π/k)‖^n * fixedDecay k n u)
      (f := fun i ↦ wave k u i ^ n) (fun _ hi ↦ inner_power hk hu hi n)
      (by linarith only [mul_le_mul_of_nonneg_left hl (pow_nonneg (norm_nonneg (pole u (π/k))) n)])
  have ht := fun i (hi : i ∈ Ico 1 (k-1)) ↦
    mul_le_mul (inner_power hk hu hi n) (inner_price hk hu hi)
      (norm_nonneg _) (by positivity)
  ⟨hr,by
    rw [freeDiff_sum]
    exact free_const_control h0 (by positivity :
      0 ≤ ‖pole u (π/k)‖ ^ n * fixedDecay k n u * (2*k*(pole u (π/k)).im))
      (fun i hi ↦ by rw [norm_mul]; exact ht i hi) (by
        linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤
          (pole u (π/k)).im * ‖pole u (π/k)‖^n by positivity)])⟩

end
end Prism
