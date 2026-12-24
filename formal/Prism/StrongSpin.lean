import Prism.LogBound
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {z y : E} {f : E → ℂ} {a : ℕ → E} {F G : E → ℂ⟦X⟧}
variable {v w : List ℕ} {c h m n : ℕ} {R x u : ℝ}

variable {d p M : ℝ}

/-- Keep the actual factor from the last summation when much smaller than dust. -/
theorem Profile.sharp (b : Profile f a R p) (hv : ∀ e ∈ v, 0 < e)
    (ht : v.length * (32*p) ≤ M) (hm : M ≤ dust*R)
    (hd : 0 < d) (hs : spare R z h d) :
    ‖coeff h (spin (zed f a v z))‖ * (4*d)^h ≤ M*d*curve h := by
  have he : ∀ c ∈ v, ∀ j < h, Spun f a R (v.erase c) j := by
    intro c _ j _
    have hp := b.fee
    have hl : (v.erase c).length ≤ v.length := List.length_erase_le
    exact b.spun (fun i hi ↦ hv i (List.mem_of_mem_erase hi))
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)).trans (ht.trans hm)) j
  rw [spin_zed,map_neg,norm_neg]
  refine (list_coeff_sum_bound v _ (by positivity)
    (fun c hc ↦ b.pick_term hv hd hs hc (he c hc))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg hd.le (curve_pos h).le)]

def drift (F : ℂ⟦X⟧) := (d⁄dX ℂ F) * F⁻¹

lemma drift_mul {A : ℂ⟦X⟧} (hA : constantCoeff A ≠ 0) :
    A * drift A = d⁄dX ℂ A := by
  rw [drift,mul_left_comm, PowerSeries.mul_inv_cancel _ hA,mul_one]

lemma drift_coeff (A : ℂ⟦X⟧) (i : ℕ) :
    coeff i (drift A) = coeff (i+1) (spin A) := by
  rw [spin,turn,mul_assoc,coeff_succ_X_mul]; rfl

lemma Profile.sharp_drift (b : Profile f a R p) (hv : ∀ e ∈ v, 0 < e)
    (ht : v.length * (32*p) ≤ M) (hm : M ≤ dust*R)
    (hs : spare R z (h+1) (3/4)) :
    ‖coeff h (drift (zed f a v z))‖ * 3^(h+1) ≤ M := by
  have hh := b.sharp hv ht hm (by norm_num) hs
  have hp := b.fee
  have hM := (show 0 ≤ v.length * (32*p) by positivity).trans ht
  rw [show (4:ℝ)*(3/4)=3 by norm_num] at hh
  rw [drift_coeff]
  exact hh.trans ((mul_le_of_le_one_right (by positivity) (curve_le _)).trans
    (mul_le_of_le_one_right hM (by norm_num)))

end
end Prism

