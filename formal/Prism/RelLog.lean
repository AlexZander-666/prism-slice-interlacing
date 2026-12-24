import Prism.CapMeasured
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}
variable {p q L R : ℝ} {F G : ℕ → ℕ → ℂ} {f : ℂ × ℂ → ℂ}

variable {z u r t : ℂ}

lemma RelErr.over_one (h : RelErr z u p) : RelErr (z/u) 1 p :=
  ⟨one_ne_zero,by rw [div_one];exact h.bound⟩

lemma RelErr.divide (h : RelErr z u p) (g : RelErr r t p) (hp : p ≤ 1/2) :
    RelErr (z/r) (u/t) (4*p) := by
  refine ⟨div_ne_zero h.base g.base,?_⟩
  have he := h.over_one.chain (g.over_one.flip hp) (by linarith only [hp])
  rw [div_div_div_comm]
  exact he.bound.trans (by linarith only)

lemma RelErr.log_norm_high (h : RelErr z u p) (hz : z ≠ 0) :
    log ‖z‖ - log ‖u‖ ≤ p := by
  rw [←log_div (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr h.base),←norm_div]
  exact (log_le_sub_one_of_pos (norm_pos_iff.mpr (div_ne_zero hz h.base))).trans (by
    have he := norm_sub_norm_le (z/u) 1
    rw [norm_one] at he
    exact he.trans h.bound)

lemma RelErr.log_norm (h : RelErr z u p) (hp : p ≤ 1/2) :
    |log ‖z‖ - log ‖u‖| ≤ 2*p :=
  abs_sub_le_iff.mpr ⟨(h.log_norm_high (h.flip hp).base).trans (by linarith only [h.nn]),
    (h.flip hp).log_norm_high h.base⟩

lemma RelErr.near_ratio (h : RelErr z u p) (g : RelErr r t p) (hp : p ≤ 1/2)
    (hb : ‖u/t-1‖ ≤ 1) : ‖z/r - u/t‖ ≤ 8*p := by
  have ht := norm_sub_norm_le (u/t) 1
  rw [norm_one] at ht
  exact (h.divide g hp).diff.trans (by
    linarith only [mul_le_mul_of_nonneg_left (show ‖u/t‖ ≤ 2 by linarith only [ht,hb]) h.nn])


end
end Prism

