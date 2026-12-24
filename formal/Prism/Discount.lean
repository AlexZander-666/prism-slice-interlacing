import Prism.FreeBound
open Real

/-! An explicit sufficient condition for the entire nonempty correction. -/
namespace Prism
noncomputable section

variable {k n : ℕ} {u x p H d : ℝ}

lemma mass_squeeze (hx : 0 ≤ p) (ht : (n:ℝ)*p ≤ 1/2) :
    (1+p)^n ≤ 1+2*((n:ℝ)*p) :=
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1+p)
    (by simpa only [add_comm] using Real.add_one_le_exp p : 1+p ≤ Real.exp p) n
  have he := exp_scale (by positivity : 0 ≤ 2*((n:ℝ)*p)) (by linarith only [ht])
  by
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
    rw [← Real.exp_nat_mul] at hh
    exact hh.trans he

lemma correction_test (hk : 1 ≤ x) (hp : 1 ≤ p) (hd : 0 < d)
    (ht : 100*x^3*p*d ≤ 1)
    (hm : x*p*d ≤ 1/2 → H ≤ 1+2*(x*p*d)) :
    8*x*(2*x*(H-1)+3*x*d*H) ≤ 1 :=
  have hx : 0 < x := by linarith only [hk]
  have hpp : 0 < p := by linarith only [hp]
  have hh := one_le_pow₀ (n := 2) hk
  have hl := mul_le_mul_of_nonneg_right hh (show 0 ≤ x*p*d by positivity)
  have h1 : x*p*d ≤ 1/2 := by linarith only [hl,ht]
  have h2 := hm h1
  have h3 : H ≤ 2 := by linarith only [h2,h1]
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ x^2 by positivity)
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ x^2*d by positivity)
  have h6 := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hk hp)
    (show 0 ≤ x^2*d by positivity)
  by linarith only [h4,h5,h6,ht,show 0 ≤ x^3*p*d by positivity]

lemma budget_mass (hk : 0 < k) (n : ℕ) (u : ℝ) :
    (k:ℝ) * budget k n u * discount k n u = n * penalty k n u := by
  rw [budget,penalty,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne'),mul_assoc]

theorem correction_ready (hk : 0 < k) (hu : 0 < u) (hh : 1 ≤ budget k n u)
    (ht : 100*(k:ℝ)^3*budget k n u*discount k n u ≤ 1) :
    SmallCorrection k n u :=
  correction_test (show (1:ℝ) ≤ k by exact_mod_cast hk) hh (exp_pos _) ht
    (fun hm ↦ by
      rw [budget_mass hk] at hm ⊢
      exact mass_squeeze (penalty_pos hu k n).le hm)


lemma fixed_threshold (hk : 1 ≤ x) (ht : 32000000*x^3 ≤ p) :
    1 ≤ p ∧ 100*x^3*p*exp (-(p/400)) ≤ 1 ∧ 8*x^2*exp (-(p/x)) ≤ 1 :=
  have hx : 0 < x := by linarith only [hk]
  have hp : 1 ≤ p := by linarith only [ht,one_le_pow₀ (n:=3) hk]
  have hp' : 0 ≤ p := zero_le_one.trans hp
  have hh := mul_le_mul_of_nonneg_right ht hp'
  have h1 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ p/400)
  have h2 := Real.add_one_le_exp (p/x)
  have h3 : 8*x^2 ≤ p/x := (le_div_iff₀ hx).mpr
    (by linarith only [ht,show 0 ≤ x^3 by positivity])
  ⟨hp, by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    linarith only [h1,hh,hp'], by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    linarith only [h2,h3]⟩

theorem fixed_coupling {v w : List ℕ} (h : Instance k v w) (hk : 3 ≤ k)
    (hn : 2*k ≤ v.length) (hu : 0 < u) (ht : 32000000*(k:ℝ)^3 ≤ budget k v.length u) :
    Coupling k v w (-(u^k)) (v.length * phi (π/k) u) :=
  have hh := fixed_threshold (by exact_mod_cast (show 1 ≤ k by omega) : 1 ≤ (k:ℝ)) ht
  comparison_direct h hk hn hu (correction_ready (by omega) hu hh.1 hh.2.1)
    (fixed_free hk hu hh.2.2)

theorem fixed_large_middle (hk : 3 ≤ k) : FixedMiddle k :=
  let J := 32000000*k^3
  have hJ : (0:ℕ) < J := by unfold J; positivity
  have he : (J:ℝ) = 32000000*(k:ℝ)^3 := by unfold J; push_cast; rfl
  ⟨J,2*k,hJ, fun _ _ h hn u hu hl hr ↦
    fixed_coupling h hk hn hu (by
      rw [← he,budget,le_div_iff₀ (by positivity : 0 < (k:ℝ)),near,
        mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
      exact le_min hl hr)⟩

end
end Prism
