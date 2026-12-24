import Prism.SplitChange
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {z y : E} {f : E → ℂ} {a : ℕ → E} {F G : E → ℂ⟦X⟧}
variable {v w : List ℕ} {c h m n : ℕ} {R x u : ℝ}

variable {p M : ℝ} {k : ℕ} {Y : ℂ → E → ℂ}

structure Parametric (Y : ℂ → E → ℂ) (a : ℕ → E) (R p : ℝ) : Prop where
  range : 2 ≤ R
  control : ∀ t : ℂ, ‖t‖ ≤ R → Profile (Y t) a R p
  origin : ∀ t : ℂ, ‖t‖ ≤ R → Y t 0 = 0
  analytic : ∀ t : ℂ, ‖t‖ ≤ R → ∀ z, ‖z‖ < R → DifferentiableAt ℂ (fun u ↦ Y u z) t

lemma Parametric.enough (b : Parametric Y a R p) : 0 < R :=
  lt_of_lt_of_le (by norm_num) b.range

lemma Parametric.parent (b : Parametric Y a R p) : Profile (Y 0) a R p :=
  b.control 0 (by rw [norm_zero]; exact b.enough.le)

lemma Parametric.child (b : Parametric Y a R p) : Profile (Y 1) a R p :=
  b.control 1 (by rw [norm_one];linarith only [b.range])

lemma Parametric.change (b : Parametric Y a R p) (r : Rate v R p M m) :
    ‖ampLog (Y 1) a v m - ampLog (Y 0) a v m‖ ≤ (M+2*fracTail m)/(R/2) := by
  have hr := b.enough
  have he : ∀ t : ℂ, ‖t‖ ≤ ‖(0:ℂ)‖+1+R/2 →
      DifferentiableAt ℂ (fun u ↦ ampLog (Y u) a v m) t ∧
      ‖ampLog (Y t) a v m‖ ≤ M+2*fracTail m := fun t ht ↦
    have hp : ‖t‖ ≤ R := by rw [norm_zero] at ht; linarith only [ht,b.range]
    ⟨(b.control t hp).diff_log r (b.origin t hp) (b.analytic t hp),
      (b.control t hp).log_bound r (b.origin t hp)⟩
  simpa only [zero_add] using cauchy_unit (g:=fun u ↦ ampLog (Y u) a v m)
    (show 0 < R/2 by positivity) (le_of_eq norm_one) he

theorem Parametric.split (b : Parametric Y a R p) (h : Instance k v w)
    (r : Rate w R p M m) (hq : (M+2*fracTail m)/(R/2) ≤ 1/2) :
    RelErr (amp (Y 1) a w m) (amp (Y 0) a v m) (432*p+2*((M+2*fracTail m)/(R/2))) :=
  b.parent.split_both b.child h r (b.origin 0 (by rw [norm_zero];exact b.enough.le))
    (b.origin 1 (by rw [norm_one]; linarith only [b.range]))
    (b.change (r.parent h b.parent.fee.le)) hq

end
end Prism

