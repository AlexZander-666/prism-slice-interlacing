import Prism.Omitted
open Metric Real Finset
namespace Prism
noncomputable section
variable {x u y r B D : ℝ} {k n m l j s i p : ℕ} {v w c : List ℕ} {inv : Bool}
variable {N : ℕ} {P Q z t : ℂ}

lemma Thin.sublist (g : Thin k n u) (hv : ∀ d ∈ c, 0 < d)
    (hn : c.length = n ∨ c.length = n+1) :
    ‖tags (omitTag k c.length u) c 0 0‖ ≤
      ‖pole u (π/k)‖^c.length * exp (-↑(coreH k)*3/4) := by
  have hp := g.huge.toll_pos
  have ha := g.frame.rates hv hn
  have ht := paid_sum hv (by positivity : 0 ≤ exp 1*toll (aspect k n))
    g.huge.toll_exp (by positivity : 0 ≤ ‖pole u (π/k)‖^c.length * exp (-(coreH k:ℝ)))
    (le_refl 0) (g.omit_bound (show n ≤ c.length by omega))
  rw [pow_zero,mul_one,mul_assoc] at ht
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1+exp 1 * toll (aspect k n))
    (by rw [add_comm]; exact Real.add_one_le_exp _ : 1+exp 1*toll (aspect k n) ≤
      exp (exp 1 * toll (aspect k n))) c.length
  rw [←exp_nat_mul] at hh
  apply (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp]
  exact show -(coreH k:ℝ)+c.length*(exp 1*toll (aspect k n)) ≤ -(coreH k:ℝ)*3/4 by
    have he : c.length * (exp 1*toll (aspect k n)) ≤ (coreH k:ℝ)/4 :=
      g.frame.scale.negative_cost ha
    linarith only [he]

lemma Thin.base (g : Thin k n u) (hv : ∀ d ∈ c, 0 < d)
    (hn : c.length = n ∨ c.length = n+1) :
    (realBase k u c:ℂ) = coreAmp k c (center u) ∧ 0 < realBase k u c ∧
      exp (-↑(coreH k)/4) ≤ realBase k u c := by
  have hh : ‖(center u:ℂ)‖ ≤ 1/1000 := g.center_mem.trans (by norm_num)
  have ht := g.frame.positive hh hv hn
  have he := g.frame.scale.amp_min (g.frame.rates hv hn) (g.frame.row hh hn)
    (coreSheet_origin _ _ _ _)
  have hu := real_of_im_zero ht.1
  refine ⟨hu,ht.2,?_⟩
  change _ ≤ ‖coreAmp k c (center u)‖ at he
  rw [← hu,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.2] at he
  exact he

lemma Thin.tail_fit (g : Thin k n u) (hv : ∀ d ∈ c, 0 < d)
    (hn : c.length = n ∨ c.length = n+1) :
    ‖tags (omitTag k c.length u) c 0 0‖ ≤
      ‖pole u (π/k)‖^c.length * (1/(k:ℝ)^1000) * realBase k u c := by
  have h0 := g.base hv hn
  apply (g.sublist hv hn).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hr : exp (-((coreH k:ℝ)/2)) ≤ 1/(k:ℝ)^1000 := g.frame.scale.tiny (by
    unfold coreH;linarith only [Nat.cast_nonneg (α:=ℝ) (cut (coreR k))])
  apply le_trans _ (mul_le_mul hr h0.2.2 (exp_pos _).le (by positivity))
  rw [← exp_add]
  exact exp_le_exp.mpr (le_of_eq (by ring))


end
end Prism

