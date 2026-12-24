import Prism.MarkedTerms
open Real Finset

/-! Scalar reduction of the two central estimates. -/
namespace Prism
noncomputable section

variable {k n : ℕ} {u S h x a : ℝ} {v w : List ℕ} {z y : ℂ}

def freeDiff (k n : ℕ) (u : ℝ) :=
  freeTail k (n+1) u - ((pole u (π/k)).re:ℂ) * freeTail k n u

def SmallFree (k n : ℕ) (u : ℝ) : Prop :=
  4*k*‖freeTail k n u‖ ≤ ‖pole u (π/k)‖^n ∧
  4*k*‖freeDiff k n u‖ ≤ (pole u (π/k)).im * ‖pole u (π/k)‖^n

def SmallCorrection (k n : ℕ) (u : ℝ) : Prop := 8*k*pairCost k n u ≤ 1

lemma freeDiff_sum (k n : ℕ) (u : ℝ) : freeDiff k n u =
    (∑ i ∈ Ico 1 (k-1), (wave k u i)^n * (wave k u i - (pole u (π/k)).re)) / k := by
  rw [freeDiff, freeTail, freeTail, ← mul_div_assoc, ← sub_div, mul_sum,←sum_sub_distrib]
  congr 1
  exact sum_congr rfl (fun i _ ↦ by rw [pow_succ]; ring)

lemma lead_pair (hk : 2 ≤ k) (hu : 0 < u) (n : ℕ) :
    traceRow k n u k 0 =
      ((2*‖pole u (π/k)‖^n/k * Real.cos (n*phi (π/k) u) : ℝ):ℂ) + freeTail k n u := by
  rw [traceRow,free_pair hk hu,(sector_level hk).pole_real hu]
  congr 2
  ring

lemma lead_difference (hk : 2 ≤ k) (hu : 0 < u) (n : ℕ) :
    traceDiff k n u k 0 =
      ((2*((pole u (π/k)).im * ‖pole u (π/k)‖^n)/k *
        (-Real.sin (n*phi (π/k) u)) : ℝ):ℂ) + freeDiff k n u :=
  have he := (sector_level hk).pole_correct hu n
  have hh : 2*(pole u (π/k)^(n+1)).re/k - (pole u (π/k)).re*(2*(pole u (π/k)^n).re/k) =
      2*((pole u (π/k)).im * ‖pole u (π/k)‖^n)/k * (-Real.sin (n*phi (π/k) u)) :=
    by rw [sub_eq_iff_eq_add.mp he]; ring
  by
    rw [traceDiff,traceRow,traceRow,free_pair hk hu, free_pair hk hu,freeDiff,←hh,
      Complex.ofReal_sub,Complex.ofReal_mul]
    ring

lemma comparison (hk : 0 < k) (hS : 0 < S) (hx : ‖(x:ℂ)-z‖ ≤ h*S)
    (hz : z = ((2*S/k*a : ℝ):ℂ) + y)
    (h1 : 8*k*h ≤ 1) (h2 : 4*k*‖y‖ ≤ S) :
    |x/(2*S/k)-a| < 1/4 :=
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have he : ‖(x:ℂ)-((2*S/k*a : ℝ):ℂ)‖ ≤ h*S + ‖y‖ :=
    (norm_sub_le_norm_sub_add_norm_sub _ z _).trans (add_le_add hx (by rw [hz,add_sub_cancel_left]))
  have hh := mul_le_mul_of_nonneg_right h1 hS.le
  by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he
    rw [div_sub' (by positivity : 2*S/k ≠ 0),abs_div,abs_of_pos (by positivity : 0 < 2*S/k),
      div_lt_iff₀ (by positivity : 0 < 2*S/k)]
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [show (k:ℝ)*(1/4*(2*S/k)) = S/2 by field_simp; ring]
    linarith only [hh,h2,mul_le_mul_of_nonneg_left he hp.le,hS]


lemma one_le_mass (hu : 0 < u) (k n : ℕ) : 1 ≤ massFactor k n u :=
  one_le_pow₀ (le_add_of_nonneg_right (penalty_pos hu k n).le)

lemma mass_le_pair (hk : 0 < k) (hu : 0 < u) (n : ℕ) :
    massFactor k n u - 1 ≤ pairCost k n u :=
  have hm := one_le_mass hu k n
  have hs : (1:ℝ) ≤ 2*k := by exact_mod_cast (show 1 ≤ 2*k by omega)
  have hd : 0 ≤ 3*k * discount k n u := by unfold discount; positivity
  le_trans (le_mul_of_one_le_left (sub_nonneg.mpr hm) hs)
    (le_add_of_nonneg_right (mul_nonneg hd (zero_le_one.trans hm)))

theorem comparison_direct (h : Instance k v w) (hk : 3 ≤ k) (hn : 2*k ≤ v.length)
    (hu : 0 < u) (hc : SmallCorrection k v.length u) (hf : SmallFree k v.length u) :
    Coupling k v w (-(u^k)) (v.length * phi (π/k) u) :=
  have hk0 : 0 < k := by omega
  have g := sector_level h.level
  have hb := g.pole_im_pos hu
  have hs := pow_pos (g.pole_pos hu) v.length
  have hm : 0 < 2*‖pole u (π/k)‖^v.length/k := by positivity
  have ht := (mul_le_mul_of_nonneg_left (mass_le_pair hk0 hu v.length)
    (by positivity : (0:ℝ) ≤ 8*k)).trans hc
  have h1 := comparison hk0 hs (row_error hk hn h.positive hu)
    (lead_pair h.level hu v.length) ht hf.1
  have hr := pair_error h hk hn hu
  have hh : |pairedValue k v w u /
      ((pole u (π/k)).im*(2*‖pole u (π/k)‖^v.length/k)) +
      Real.sin (v.length * phi (π/k) u)| < 1/4 := by
    rw [mul_assoc (pairCost _ _ _)] at hr
    have h2 := comparison hk0 (mul_pos hb hs) hr
      (lead_difference h.level hu v.length) hc hf.2
    rw [sub_neg_eq_add] at h2
    rw [show (pole u (π/k)).im*(2*‖pole u (π/k)‖^v.length/k) =
        2*((pole u (π/k)).im * ‖pole u (π/k)‖^v.length)/k by ring]
    exact h2
  ⟨(pole u (π/k)).re,_,_, hb,hm,h1.trans (by norm_num), by
    unfold pairedValue rowValue at hh
    rw [h.length] at hh
    exact hh⟩

end
end Prism
