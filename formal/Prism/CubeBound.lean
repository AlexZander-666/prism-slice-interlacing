import Prism.NegativeTrace
import Prism.FixedCuts
open Real Finset

/-! Rational bounds for the two perturbations at level two. -/
namespace Prism
noncomputable section

variable {m n : ℕ} {y u R a : ℝ}

def cubic (r y : ℝ) : ℝ :=
  1 + r*y + r*(r-1)/2*y^2 + r*(r-1)*(r-2)/6*y^3

lemma falling_pos (m : ℕ) : 0 ≤ (m:ℝ)*(m-1:ℝ)*(m-2:ℝ) :=
  if h : 2 ≤ m then
    have h' : (2:ℝ) ≤ m := by exact_mod_cast h
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
  else by interval_cases m <;> norm_num

lemma cubic_le (hy : 0 ≤ y) : ∀ m : ℕ, cubic m y ≤ (1+y)^m
  | 0 => by simp [cubic]
  | m+1 =>
    have he : cubic m y * (1+y) =
        cubic (↑(m+1:ℕ)) y + (m:ℝ)*(m-1:ℝ)*(m-2:ℝ)*y^4/6 := by
      unfold cubic
      rw [Nat.cast_add, Nat.cast_one]
      ring
    have hz := div_nonneg (mul_nonneg (falling_pos m) (pow_nonneg hy 4)) (show (0:ℝ) ≤ 6 by norm_num)
    (le_add_of_nonneg_right hz).trans (he.symm.le.trans (by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (cubic_le hy m) (by positivity)))


lemma cubic_lower (hn : 100 ≤ n) (hm : m = n/2) (hy : 0 ≤ y) :
    1 + 49/100*((n:ℝ)*y) + 115/1000*((n:ℝ)*y)^2 +
      16/1000*((n:ℝ)*y)^3 ≤ cubic m y :=
  have hh : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hd : (n:ℝ) ≤ 2*m+1 := by exact_mod_cast (show n ≤ 2*m+1 by omega)
  have h1 : 49/100*(n:ℝ) ≤ m := by linarith only [hh, hd]
  have h2 : 48/100*(n:ℝ) ≤ (m:ℝ)-1 := by linarith only [hh, hd]
  have h3 : 47/100*(n:ℝ) ≤ (m:ℝ)-2 := by linarith only [hh, hd]
  have hu := mul_le_mul h1 h2 (by positivity) (by positivity)
  have ht := mul_le_mul hu h3 (by positivity) (le_trans (by positivity) hu)
  have hb := mul_le_mul_of_nonneg_right hu (pow_nonneg hy 2)
  have hc := mul_le_mul_of_nonneg_right ht (pow_nonneg hy 3)
  by
    unfold cubic
    linarith only [mul_le_mul_of_nonneg_right h1 hy, hb, hc,
      mul_nonneg (sq_nonneg (n:ℝ)) (sq_nonneg y),
      mul_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3) (pow_nonneg hy 3)]

lemma cubic_strict (hy : 0 ≤ y) :
    5/4*y < 1 + 49/100*y + 115/1000*y^2 + 16/1000*y^3 := by
  linarith only [mul_nonneg (sq_nonneg (y-2)) (show 0 ≤ y+4 by linarith),
    sq_nonneg (115*y-284)]


lemma level_two_scale (hn : 100 ≤ n) (hu : 0 < u) (hr : 0 < R)
    (hs : R^2 = 1+u^2) :
    5/4*(n*u^2) < R^n ∧ 8*u < R^n :=
  have hm : 2*(n/2) ≤ n := by omega
  have hr1 : 1 ≤ R := by nlinarith only [hr,hs,sq_nonneg u]
  have hh : (1+u^2)^(n/2) ≤ R^n := by
    rw [← hs, ← pow_mul]
    exact pow_le_pow_right₀ hr1 hm
  have ht := (cubic_lower hn rfl (sq_nonneg u)).trans ((cubic_le (sq_nonneg u) _).trans hh)
  have h1 : (100:ℝ) ≤ n := by exact_mod_cast hn
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg u)
  ⟨(cubic_strict (show 0 ≤ (n:ℝ)*u^2 by positivity)).trans_le ht, by
    linarith only [ht,h2,sq_nonneg (49*u-4),sq_nonneg ((n:ℝ)*u^2),
      pow_nonneg (show 0 ≤ (n:ℝ)*u^2 by positivity) 3]⟩

lemma level_two_main (hn : 100 ≤ n) (hu : 0 < u) (hr : 0 < R)
    (hs : R^2 = 1+u^2) (ha : 0 ≤ a) (hb : a ≤ n) :
    |a*u^2/R^n| < 4/5 := by
  rw [abs_of_nonneg (by positivity : 0 ≤ a*u^2/R^n), div_lt_iff₀ (pow_pos hr _)]
  linarith only [(level_two_scale hn hu hr hs).1, mul_le_mul_of_nonneg_right hb (sq_nonneg u)]

lemma level_two_error (hn : 100 ≤ n) (hu : 0 < u) (hr : 0 < R)
    (hs : R^2 = 1+u^2) (ha : 0 ≤ a) (hb : a ≤ 2) :
    |a*u/R^n| < 1/4 := by
  rw [abs_of_nonneg (by positivity : 0 ≤ a*u/R^n), div_lt_iff₀ (pow_pos hr _)]
  linarith only [(level_two_scale hn hu hr hs).2, mul_le_mul_of_nonneg_right hb hu.le]

end
end Prism
