import Prism.FoldLabels
open Metric Real Finset
namespace Prism
noncomputable section
variable {x u y r B D : ℝ} {k n m l j s i p : ℕ} {v w c : List ℕ} {inv : Bool}
variable {N : ℕ} {P Q z t : ℂ}

open scoped ComplexConjugate
lemma Thin.keep_sum (g : Thin k n u) (hv : ∀ d ∈ c, 0 < d)
    (hn : c.length = n ∨ c.length = n+1) :
    tags (keepSum k c.length u) c 0 0 =
      (↑(realBase k u c / k:ℝ):ℂ) * waveSum k u c := by
  have ⟨he,hp,_⟩ := g.base hv hn
  have hb := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [show keepSum k c.length u = fun s j ↦ ∑ i ∈ range (band k), keepTag k c.length u i s j
      from rfl, tags_sum, waveSum,mul_sum,Complex.ofReal_div,Complex.ofReal_natCast]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [keepTag_sum hv,wavTerm,Prism.transfer,←he]
  field_simp

lemma Thin.row_split (g : Thin k n u) (hv : ∀ d ∈ c, 0 < d)
    (hn : c.length = n ∨ c.length = n+1) :
    rowValue k c u = (tags (omitTag k c.length u) c 0 0).re +
      2*(realBase k u c/k)*(waveSum k u c).re := by
  have he := congrArg Complex.re (g.tags_full hv (by omega))
  rw [g.keep_sum hv hn,Complex.ofReal_re,Complex.add_re,Complex.add_re,Complex.conj_re,
    Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re] at he
  linarith only [he]

lemma Thin.row_error (g : Thin k n u) (hv : ∀ d ∈ c, 0 < d)
    (hn : c.length = n ∨ c.length = n+1) :
    measured k u c - (waveSum k u c).re =
      (k:ℝ)/2 * (tags (omitTag k c.length u) c 0 0).re / realBase k u c := by
  have hk := g.kp
  have hp := (g.base hv hn).2.1
  rw [measured,g.row_split hv hn]
  field_simp
  ring

lemma Thin.scaled_cost (g : Thin k n u) (hp : 0 < B) (hd : 0 < D) :
    (k:ℝ)/2 * (D*(1/(k:ℝ)^1000)*B) / B ≤ D/(100*k) := by
  have hk := g.kp
  field_simp
  linarith only [g.big,le_self_pow₀ (by linarith only [g.big] : 1 ≤ (k:ℝ)) (by decide : (998:ℕ) ≠ 0)]

theorem Thin.accurate (g : Thin k n u) (hv : ∀ d ∈ c, 0 < d)
    (hn : c.length = n ∨ c.length = n+1) : BandAccuracy k u c := by
  have hp := (g.base hv hn).2.1
  have ht := (Complex.abs_re_le_norm _).trans (g.tail_fit hv hn)
  have hk := g.kp
  refine ⟨hp,?_⟩
  rw [g.row_error hv hn,abs_div,abs_of_pos hp,abs_mul,abs_of_pos (by positivity : 0 < (k:ℝ)/2)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) hp.le).trans
    (g.scaled_cost hp (pow_pos ((sector_level g.large.level).pole_pos g.pos) _))


end
end Prism

