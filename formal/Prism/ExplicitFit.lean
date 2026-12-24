import Prism.Fixed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Real

/-! One effective bound for every fixed layer, using only powers of two. -/
namespace Prism
noncomputable section

variable {k n L Y : ℕ}

lemma le_two_pow (m : ℕ) : (m:ℝ) ≤ 2^m := by
  exact_mod_cast (Nat.lt_two_pow_self (n:=m)).le

lemma exp_bound_two (Y : ℕ) : Real.exp (4*(Y:ℝ)) ≤ 2^(8*Y) :=
  have ht : Real.exp 1 ≤ 2^2 := by linarith only [Real.exp_one_lt_three]
  have he := pow_le_pow_left₀ (exp_pos _).le ht (4*Y)
  by
    rw [←Real.exp_nat_mul,←pow_mul, mul_one,Nat.cast_mul,Nat.cast_ofNat,
      show 2*(4*Y)=8*Y by ring] at he
    exact he

lemma fit_cost (k Y : ℕ) :
    400 * exp (4*(Y:ℝ)) * (Y:ℝ)^2 * ((8*(k:ℝ))^k)^3 ≤
      2^(10+10*Y+24*k^2) :=
  have h1 : (400:ℝ) ≤ 2^(10:ℕ) := by norm_num
  have h2 := mul_le_mul h1 (exp_bound_two Y) (by positivity) (by positivity)
  have h3 := mul_le_mul h2 (pow_le_pow_left₀ (by positivity) (le_two_pow Y) 2)
    (by positivity) (by positivity)
  have h4 : ((8*(k:ℝ))^k)^3 ≤ ((2^(8*k):ℝ)^k)^3 :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity)
      (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using le_two_pow (8*k)) k) 3
  have h5 := mul_le_mul h3 h4 (by positivity) (by positivity)
  by
    rw [← pow_add,← pow_mul (2:ℝ),← pow_add,← pow_mul (2:ℝ),←pow_mul (2:ℝ),←pow_add,
      show 10+8*Y+Y*2+8*k*k*3=10+10*Y+24*k^2 by ring] at h5
    exact h5

lemma fit_cost_sufficient (hk : 0 < k) (hn : 0 < n)
    (h : 400 * exp (4*(Y:ℝ)) * (Y:ℝ)^2 * ((8*(k:ℝ))^k)^3 ≤ n) :
    4*exp (4*(Y:ℝ)) * (Y:ℝ)^2/n ≤ tiny k^3/100 := by
  rw [tiny, inv_pow,inv_pow]
  field_simp
  linarith only [h]


lemma fit_radius (h : 2^(10+10*Y+24*k^2) ≤ n) :
    4*Y ≤ n ∧ 8*(Y:ℝ)^2 ≤ n :=
  have h1 : 2^(2+Y) ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2+Y ≤ 10+10*Y+24*k^2)).trans h
  have h2 : 2^(3+Y*2) ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3+Y*2 ≤ 10+10*Y+24*k^2)).trans h
  have h3 := Nat.lt_two_pow_self (n:=Y)
  have h4 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h3.le 2)
  by
    rw [pow_add] at h1
    rw [pow_add,pow_mul] at h2
    exact ⟨(Nat.mul_le_mul_left 4 h3.le).trans h1,
      by exact_mod_cast (h4.trans h2 : 8*Y^2 ≤ n)⟩

lemma explicit_fit (hk : 0 < k) (h : 2^(10+10*Y+24*k^2) ≤ n) :
    Fit n k Y ∧ 8*(Y:ℝ)^2 ≤ n :=
  have hn : 0 < n := lt_of_lt_of_le (by positivity) h
  have h1 := (fit_cost k Y).trans (by exact_mod_cast h : (2:ℝ)^(10+10*Y+24*k^2) ≤ n)
  have hr := fit_radius h
  ⟨⟨hn,by exact_mod_cast hr.1,fit_cost_sufficient hk hn h1⟩, hr.2⟩

def cutoff (k L : ℕ) := 2 ^ (50*L*k^2)

lemma cutoff_lower (hk : 2 ≤ k) (hL : 10 ≤ L) :
    2^(10+10*(4*L*k^2)+24*k^2) ≤ cutoff k L :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (by
    have h1 := Nat.mul_le_mul_right (k^2) hL
    have h2 := Nat.pow_le_pow_left hk 2
    nlinarith only [h1,h2])

end
end Prism
