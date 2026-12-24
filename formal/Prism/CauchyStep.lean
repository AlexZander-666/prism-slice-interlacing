import Prism.SeriesDiff
import Mathlib.Analysis.Complex.Liouville

/-! Cauchy estimate with one extra unit of free radius. -/
namespace Prism
open Metric
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {g : E → ℂ} {z a : E} {R r M : ℝ}

lemma move_norm (z a : E) (ha : ‖a‖ ≤ 1) (t : ℂ) :
    ‖z+t • a‖ ≤ ‖z‖ + ‖t‖ :=
  (norm_add_le _ _).trans (add_le_add le_rfl (by
    rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) ha))

lemma cauchy_unit (hr : 0 < r) (ha : ‖a‖ ≤ 1)
    (hg : ∀ y, ‖y‖ ≤ ‖z‖+1+r → DifferentiableAt ℂ g y ∧ ‖g y‖ ≤ M) :
    ‖g (z+a)-g z‖ ≤ M/r :=
  let f : ℂ → ℂ := fun t ↦ g (z+t • a)
  have hs : ∀ t : ℂ, ‖t‖ ≤ 1+r → DifferentiableAt ℂ f t ∧ ‖f t‖ ≤ M :=
    fun t ht ↦
      have he := hg (z+t • a) (by linarith only [ht,move_norm z a ha t])
      ⟨DifferentiableAt.comp (g:=g) (f:=fun u : ℂ ↦ z+u • a)
        t he.1 ((differentiableAt_id.smul (differentiableAt_const a)).const_add z), he.2⟩
  have hd : ∀ t ∈ closedBall (0:ℂ) 1, DifferentiableAt ℂ f t :=
    fun t ht ↦ (hs t (by rw [mem_closedBall,dist_zero_right] at ht;linarith)).1
  have hu : ∀ t ∈ closedBall (0:ℂ) 1, ‖deriv f t‖ ≤ M/r := fun t ht ↦
    have hb : ∀ w ∈ closedBall t r, DifferentiableAt ℂ f w ∧ ‖f w‖ ≤ M := fun w hw ↦
      hs w (by
        rw [←dist_zero_right,add_comm]
        exact (dist_triangle w t 0).trans (add_le_add (mem_closedBall.mp hw)
          (mem_closedBall.mp ht)))
    have hc : DifferentiableOn ℂ f (closedBall t r) :=
      fun w hw ↦ (hb w hw).1.differentiableWithinAt
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      (hc.diffContOnCl_ball Set.Subset.rfl) (fun w hw ↦ (hb w (sphere_subset_closedBall hw)).2)
  by simpa only [f,zero_smul,one_smul,add_zero,sub_zero,norm_one,mul_one] using
    (convex_closedBall (0:ℂ) 1).norm_image_sub_le_of_norm_deriv_le hd hu
      (mem_closedBall_self zero_le_one) (show (1:ℂ) ∈ closedBall 0 1 by simp)

end
end Prism

