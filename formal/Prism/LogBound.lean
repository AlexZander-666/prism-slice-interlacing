import Prism.PickMajor
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {z y : E} {f : E → ℂ} {a : ℕ → E} {F G : E → ℂ⟦X⟧}
variable {v w : List ℕ} {c h m n : ℕ} {R x u : ℝ}

variable {d p : ℝ}

lemma list_coeff_sum_bound (s : List ℕ) (Q : ℕ → ℂ⟦X⟧)
    (hu : 0 ≤ u) (hs : ∀ c ∈ s, ‖coeff h (Q c)‖*u ≤ p) :
    ‖coeff h (s.map Q).sum‖*u ≤ s.length * p := by
  induction s with
  | nil => simp
  | cons c s ih =>
    rw [List.map_cons,List.sum_cons,map_add,List.length_cons,Nat.cast_add_one,add_mul,one_mul,
      add_comm _ p]
    exact (mul_le_mul_of_nonneg_right (norm_add_le _ _) hu).trans
      (by
        rw [add_mul]
        exact add_le_add (hs c List.mem_cons_self)
          (ih fun i hi ↦ hs i (List.mem_cons_of_mem _ hi)))

theorem Profile.spun (b : Profile f a R p) (hv : ∀ e ∈ v, 0 < e)
    (ht : v.length * (32*p) ≤ dust*R) (h : ℕ) : Spun f a R v h := by
  induction h using Nat.strong_induction_on generalizing v with
  | h h ih =>
    intro z d hd hs
    rw [spin_zed,map_neg,norm_neg]
    have he : ∀ c ∈ v, ∀ j < h, Spun f a R (v.erase c) j := by
      intro c hc j hj
      have hp := b.fee
      have hl : (v.erase c).length ≤ v.length := List.length_erase_le
      exact ih j hj (fun i hi ↦ hv i (List.mem_of_mem_erase hi))
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)).trans ht)
    refine (list_coeff_sum_bound v _ (by positivity)
      (fun c hc ↦ b.pick_term hv hd hs hc (he c hc))).trans ?_
    linarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg hd.le (curve_pos h).le)]

end
end Prism

