import Prism.Decode
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {v w : List ℕ} {c d s j m n k i : ℕ}
variable {z : ℂ × ℂ} {f : ℂ × ℂ → ℂ} {p R M : ℝ} {F G : ℕ → ℕ → ℂ}


def GridReal (f : ℂ × ℂ → ℂ) (m : ℕ) : Prop :=
  ∀ s j : ℕ, j ≤ s → s ≤ m → (Complex.exp (f (tagPos s j))).im = 0

lemma tags_real (hv : ∀ d ∈ v, 0 < d) (hj : j ≤ s)
    (hh : ∀ a b, b ≤ a → (F a b).im = 0) :
    (tags F v s j).im = 0 := by
  induction v generalizing s j with
  | nil => exact hh _ _ hj
  | cons d v ih =>
    have hp := hv d List.mem_cons_self
    have ht := fun l hl ↦ hv l (List.mem_cons_of_mem d hl)
    rw [tags,Complex.sub_im,ih ht hj,ih ht (by omega : j+1 ≤ s+d),sub_zero]

lemma GridReal.real_amp (g : GridReal f m) (hv : ∀ d ∈ v, 0 < d) :
    (amp f tagStep v m).im = 0 := by
  rw [amp_tags _ _ hv]
  apply tags_real hv le_rfl
  intro i j hj
  rw [cutTag]
  split
  · exact g i j hj (by assumption)
  · rfl

lemma real_of_im_zero {z : ℂ} (hz : z.im = 0) : (z.re:ℂ) = z := by
  apply Complex.ext <;> simp [hz]

lemma RelErr.real_pos {z w : ℂ} (h : RelErr z w p) (hp : p < 1)
    (hw : w.im = 0) (hu : 0 < w.re) : 0 < z.re := by
  have ht : ‖w‖ = w.re := calc
    _ = ‖(w.re:ℂ)‖ := by rw [real_of_im_zero hw]
    _ = w.re := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu]
  have he := (Complex.abs_re_le_norm (z-w)).trans h.diff
  rw [Complex.sub_re,ht] at he
  linarith only [(abs_le.mp he).1,mul_lt_of_lt_one_left hu hp]

theorem Profile.positive (b : Profile f tagStep R p) (r : Rate v R p M m)
    (hf : f 0 = 0) (hg : GridReal f m) :
    0 < (amp f tagStep v m).re := by
  induction v with
  | nil =>
    rw [amp,zed,chunk_const,hf,Complex.exp_zero,Complex.one_re]
    exact zero_lt_one
  | cons c v ih =>
    have hr := r.rest b.fee.le
    have ht := (b.remove_head r hf).flip (by linarith only [b.low])
    exact ht.real_pos (by linarith only [b.low]) (hg.real_amp hr.positive) (ih hr)

end
end Prism

