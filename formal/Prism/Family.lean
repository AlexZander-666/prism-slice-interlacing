import Prism.Chart
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {z y : E} {f : E → ℂ} {a : ℕ → E} {F G : E → ℂ⟦X⟧}
variable {v w : List ℕ} {c h m n : ℕ} {R x u : ℝ}

variable {p M : ℝ} {Y : ℂ → E → ℂ} {t : ℂ}

omit [NormedSpace ℂ E] in
lemma family_zed (hy : ∀ w, ‖w‖ < R → DifferentiableAt ℂ (fun u ↦ Y u w) t)
    (ha : ∀ c, ‖a c‖ ≤ c) (v : List ℕ) (hz : ‖z‖+m < R) :
    JetDiff (fun u ↦ zed (Y u) a v z) m t := by
  induction v generalizing z m with
  | nil =>
    intro i _
    simp only [zed,coeff_C]
    split
    · exact (hy z (by linarith [Nat.cast_nonneg (α:=ℝ) m])).cexp
    · exact differentiableAt_const _
  | cons c v ih =>
    intro i hi
    simp only [zed,map_sub,coeff_X_pow_mul']
    apply (ih hz i hi).fun_sub
    by_cases ht : c ≤ i
    · simp only [if_pos ht]
      have hh : ‖z+a c‖+(i-c:ℕ) < R := by
        rw [Nat.cast_sub ht]
        linarith [Nat.cast_le (α:=ℝ) |>.mpr hi,norm_add_le z (a c),ha c]
      exact ih hh _ le_rfl
    · simp only [if_neg ht]
      exact differentiableAt_const _

def ampLog (f : E → ℂ) (a : ℕ → E) (v : List ℕ) (m : ℕ) :=
  chart (zed f a v 0) m

lemma Profile.exp_log (b : Profile f a R p) (r : Rate v R p M m) (hf : f 0 = 0) :
    Complex.exp (ampLog f a v m) = amp f a v m :=
  (b.good r hf).exp_chart

lemma Profile.log_bound (b : Profile f a R p) (r : Rate v R p M m) (hf : f 0 = 0) :
    ‖ampLog f a v m‖ ≤ M+2*fracTail m :=
  (b.good r hf).chart_bound

lemma Profile.nonzero (b : Profile f a R p) (r : Rate v R p M m) (hf : f 0 = 0) :
    amp f a v m ≠ 0 :=
  (b.good r hf).nonzero

lemma Profile.diff_amp (b : Profile (Y t) a R p) (r : Rate v R p M m)
    (hy : ∀ w, ‖w‖ < R → DifferentiableAt ℂ (fun u ↦ Y u w) t) :
    DifferentiableAt ℂ (fun u ↦ amp (Y u) a v m) t :=
  (family_zed hy b.size v (r.space.inside b.pos (by norm_num))).chunk 1

lemma Profile.diff_log (b : Profile (Y t) a R p) (r : Rate v R p M m) (hf : Y t 0 = 0)
    (hy : ∀ w, ‖w‖ < R → DifferentiableAt ℂ (fun u ↦ Y u w) t) :
    DifferentiableAt ℂ (fun u ↦ ampLog (Y u) a v m) t :=
  (family_zed hy b.size v (r.space.inside b.pos (by norm_num))).chart (b.good r hf)

end
end Prism

