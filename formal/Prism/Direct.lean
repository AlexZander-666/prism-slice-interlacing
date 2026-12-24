import Prism.FoldSum
open Real Finset

/-! The joint regime outside the slow-growth central interval. -/
namespace Prism
noncomputable section

variable {k n : ℕ} {u x T : ℝ} {v w : List ℕ}

def aspect (k n : ℕ) := (n:ℝ)/k

lemma discount_polynomial (hx : 10^16 ≤ x) (ht : x ≤ 36*T) :
    1 ≤ T ∧ 100*x^3*T*exp (-(T/400)) ≤ 1 :=
  have hx0 : 0 ≤ x := by linarith only [hx]
  have h1 : 10^13 ≤ T := by linarith only [hx,ht]
  have hp : 0 ≤ T := by linarith only [h1]
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 ht 3) hp
  have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h1 2) (pow_nonneg hp 4)
  have h4 := Real.pow_div_factorial_le_exp (T/400) (by positivity) 6
  ⟨by linarith only [h1],by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    norm_num [Nat.factorial] at h4
    linarith only [h2,h3,h4,pow_nonneg hp 4]⟩

lemma discount_logarithmic (hx : 0 < x) (ht : 10^8*log x ≤ 2*T) (hl : 10^9 ≤ 2*T) :
    1 ≤ T ∧ 100*x^3*T*exp (-(T/400)) ≤ 1 :=
  have hp : 1 ≤ T := by linarith only [hl]
  have h1 : x^3 ≤ exp (T/800) := by
    rw [←Real.exp_log hx, ←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    norm_num
    linarith only [ht,hl]
  have h2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ T/800 by linarith only [hp])
  have h3 : 100*T ≤ exp (T/800) := by
    linarith only [h2,hp,mul_le_mul_of_nonneg_right hl (show 0 ≤ T by linarith only [hp])]
  ⟨hp, by
    rw [exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _),
      show T/400=T/800+T/800 by ring,exp_add,mul_right_comm]
    exact mul_le_mul h3 h1 (by positivity) (exp_pos _).le⟩

lemma aspect_budget (k n : ℕ) (u : ℝ) : budget k n u = aspect k n * near u := by
  rw [budget,aspect,div_mul_eq_mul_div]

lemma bulk_lower (hk : 0 < k) (he : inBulk k n (near u)) (hv : near u ≤ 1/2) :
    (k:ℝ) ≤ 36*budget k n u :=
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have ht := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
      (show 1/2 ≤ 1-near u by linarith only [hv]) 2) (sq_nonneg (k:ℝ))
  by
    unfold inBulk at he
    rw [budget,←mul_div_assoc,le_div_iff₀ hp]
    linarith only [ht,he]


def slow (k n : ℕ) (u : ℝ) :=
  1/2 < near u ∧ aspect k n < 10^8 * Real.log k

lemma bulk_correction (hk : 10^16 ≤ k) (hu : 0 < u) (he : inBulk k n (near u))
    (hx : 10^9 ≤ aspect k n) (hd : ¬ slow k n u) : SmallCorrection k n u :=
  have hp : 0 < k := by norm_num at hk;omega
  if hl : near u ≤ 1/2 then
    have hh := discount_polynomial (by exact_mod_cast hk) (bulk_lower hp he hl)
    correction_ready hp hu hh.1 hh.2
  else
    have h1 := lt_of_not_ge hl
    have h2 : 10^8 * log (k:ℝ) ≤ aspect k n :=
      le_of_not_gt fun h ↦ hd ⟨h1,h⟩
    have h3 : aspect k n ≤ 2 * budget k n u := by
      rw [aspect_budget]
      linarith only [mul_le_mul_of_nonneg_left h1.le
        (show 0 ≤ aspect k n by unfold aspect; positivity)]
    have hh := discount_logarithmic (Nat.cast_pos.mpr hp) (h2.trans h3) (hx.trans h3)
    correction_ready hp hu hh.1 hh.2

theorem joint_direct (h : Instance k v w) (hk : 10^16 ≤ k) (hn : 2*k ≤ v.length)
    (hx : 10^9 ≤ aspect k v.length) (hu : 0 < u) (he : inBulk k v.length (near u))
    (hd : ¬ slow k v.length u) :
    Coupling k v w (-(u^k)) (v.length * phi (π/k) u) :=
  have hc := bulk_correction hk hu he hx hd
  have h0 : 100000 ≤ k := (by norm_num : 100000 ≤ 10^16).trans hk
  comparison_direct h (by omega) hn hu hc (joint_free (by omega) (by omega) (by omega) hu he)

def SlowEstimate (k : ℕ) (v w : List ℕ) : Prop :=
  ∀ u, 0 < u → inBulk k v.length (near u) → slow k v.length u →
    Coupling k v w (-(u^k)) (v.length * phi (π/k) u)

theorem joint_central (h : Instance k v w) (hk : 10^16 ≤ k) (hn : 2*k ≤ v.length)
    (hx : 10^9 ≤ aspect k v.length) (hs : SlowEstimate k v w)
    (hu : 0 < u) (he : inBulk k v.length (near u)) :
    Coupling k v w (-(u^k)) (v.length * phi (π/k) u) :=
  (Classical.em (slow k v.length u)).elim (hs _ hu he) (joint_direct h hk hn hx hu he)

end
end Prism
