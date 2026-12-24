import Prism.Adjusted
import Prism.SectionSigns
open Finset Real

/-! One generating series dominates all four approximation errors. -/
namespace Prism
noncomputable section

variable {n T k r : ℕ} {p y A M : ℝ}

lemma uncapped_upper (hn : 0 < n) (T : ℕ) :
    (n:ℝ)^T / T.factorial ≤ uncapped n T :=
  have hh := Nat.pow_le_choose (α := ℝ) T (T+(n-1))
  by simpa only [uncapped, show T+(n-1)+1-T = n by omega] using hh

lemma hasSum_uncapped (hn : 0 < n) (hp : 0 ≤ p) (h1 : p < 1) :
    HasSum (fun T : ℕ ↦ (uncapped n T : ℝ)*p^T) (1/(1-p)^n) :=
  have hs := hasSum_choose_mul_geometric_of_norm_lt_one (n-1)
    (show ‖p‖ < 1 by simpa only [Real.norm_eq_abs, abs_of_nonneg hp] using h1)
  by simpa only [uncapped, Nat.choose_symm_add (b := n-1), Nat.sub_add_cancel hn] using hs

lemma hasSum_distinct (n : ℕ) (p : ℝ) :
    HasSum (fun T : ℕ ↦ (n.choose T:ℝ)*p^T) ((1+p)^n) :=
  have hv : ∀ T ∉ range (n+1), (n.choose T:ℝ)*p^T = 0 :=
    fun T hT ↦ by
      rw [Nat.choose_eq_zero_of_lt (show n < T by simp only [mem_range] at hT; omega),
        Nat.cast_zero, zero_mul]
  by
    rw [add_comm, add_pow]
    simpa only [one_pow, mul_one, mul_comm _ (p^_)] using hasSum_sum_of_ne_finset_zero hv


def deficit (n : ℕ) (p : ℝ) (T : ℕ) :=
  ((uncapped n T : ℝ) - n.choose T)*p^T

def deficitSum (n : ℕ) (p : ℝ) := 1/(1-p)^n - (1+p)^n

lemma hasSum_deficit (hn : 0 < n) (hp : 0 ≤ p) (h1 : p < 1) :
    HasSum (deficit n p) (deficitSum n p) := by
  unfold deficit
  simpa only [deficitSum, sub_mul] using
    (hasSum_uncapped hn hp h1).sub (hasSum_distinct n p)

lemma deficit_nonneg (hn : 0 < n) (hp : 0 ≤ p) (T : ℕ) :
    0 ≤ deficit n p T :=
  mul_nonneg (sub_nonneg.mpr ((Nat.choose_le_pow_div T n).trans (uncapped_upper hn T)))
    (pow_nonneg hp T)


lemma deficit_product (n : ℕ) (h1 : p < 1) :
    deficitSum n p = (1/(1-p)^n) * (1 - (1-p^2)^n) :=
  have hp : (1-p)^n ≠ 0 := (pow_pos (sub_pos.mpr h1) _).ne'
  by
    rw [deficitSum, show 1-p^2 = (1-p)*(1+p) by ring, mul_pow,
      mul_sub, mul_one, ← mul_assoc, div_mul_cancel₀ _ hp, one_mul]

lemma bernoulli_error (n : ℕ) (hp : 0 ≤ p) (h1 : p ≤ 1/2) :
    1-(1-p^2)^n ≤ n*p^2 :=
  have h : -2 ≤ -p^2 := by nlinarith
  have hh := one_add_mul_le_pow h n
  by rw [← sub_eq_add_neg] at hh; linarith only [hh]

lemma geometric_exp (n : ℕ) (hp : 0 ≤ p) (h1 : p ≤ 1/2) :
    1/(1-p)^n ≤ exp (n*(2*p)) :=
  have h : 1/(1-p) ≤ 2*p+1 :=
    (div_le_iff₀ (by linarith : 0 < 1-p)).mpr (by nlinarith)
  have he := h.trans (Real.add_one_le_exp (2*p))
  have h0 : 0 ≤ 1/(1-p) := div_nonneg zero_le_one (by linarith only [h1])
  by
    rw [exp_nat_mul]
    simpa only [div_pow, one_pow] using pow_le_pow_left₀ h0 he n

theorem deficit_le (n : ℕ) (hp : 0 ≤ p) (h1 : p ≤ 1/2) :
    deficitSum n p ≤ exp (n*(2*p)) * (n*p^2) :=
  (deficit_product n (by linarith only [h1] : p < 1)).trans_le
    ((mul_le_mul_of_nonneg_left (bernoulli_error n hp h1)
      (div_nonneg zero_le_one (pow_nonneg (by linarith only [h1]) _))).trans
      (mul_le_mul_of_nonneg_right (geometric_exp n hp h1) (by positivity)))


structure Fit (n k : ℕ) (Y : ℝ) : Prop where
  length : 0 < n
  radius : 4 * Y ≤ n
  error : 4 * exp (4*Y) * Y^2/n ≤ tiny k^3/100

variable {Y : ℝ}

lemma Fit.half (fit : Fit n k Y) (hy : y ≤ Y) : 2 * (y/n) ≤ 1/2 :=
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr fit.length
  by
    rw [← mul_div_assoc, div_le_iff₀ hn]
    linarith only [fit.radius, hy]

lemma Fit.small (fit : Fit n k Y) (hy : 0 ≤ y) (hu : y ≤ Y) :
    deficitSum n (2 * (y/n)) ≤ tiny k^3/100 :=
  have hn : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr fit.length).ne'
  have h1 : (n:ℝ)*(2*(2*(y/n))) = 4*y := by field_simp; ring
  have h2 : (n:ℝ)*(2*(y/n))^2 = 4*y^2/n := by field_simp; ring
  have he := deficit_le n (show 0 ≤ 2*(y/n) by positivity) (fit.half hu)
  have hexp : exp (4*y) ≤ exp (4*Y) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu (by norm_num))
  have hpow : 4*y^2/n ≤ 4*Y^2/n :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hu _) (by norm_num)) (by positivity)
  by
    rw [h1, h2] at he
    exact he.trans ((mul_le_mul hexp hpow (by positivity) (exp_pos _).le).trans
      ((by ring : exp (4*Y)*(4*Y^2/n) = 4*exp (4*Y)*Y^2/n).trans_le fit.error))

end
end Prism

