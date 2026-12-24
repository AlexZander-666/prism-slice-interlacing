import Prism.Merge
import Mathlib.Analysis.Real.Pi.Bounds
open Real Finset

/-! Rational, summable weights for the remaining odd rays. The block
    estimates leave room for the change in the complex amplitude. -/
namespace Prism
noncomputable section

variable {n k j i : ℕ} {x y a b : ℝ}

def rayDen (x : ℝ) := 10*(2*x+1)*x*(x+1)

lemma pow_block (ha : 0 ≤ a) (hm : (2*j)*(n/(2*j)) ≤ n)
    (hx : x ≤ 1+(↑(n/(2*j):ℕ):ℝ)*a) (hx' : 0 ≤ x) :
    (x^j)^2 ≤ (1+a)^n :=
  have hh := hx.trans (one_add_mul_le_pow (a := a) (by linarith only [ha]) (n/(2*j)))
  have ht := pow_le_pow_left₀ hx' hh (j*2)
  by
    rw [←pow_mul] at ht ⊢
    exact ht.trans (pow_le_pow_right₀ (le_add_of_nonneg_right ha)
      (by rw [mul_comm _ (j*2), mul_comm j]; exact hm))

lemma grow_block (h : 2 ≤ y) : 15*y^2 ≤ (1+21/1000*y)^100 :=
  let t := (21:ℝ)*(y-2)/1042
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) (by norm_num)
  have hs : y/2 ≤ (1+t)^50 :=
    le_trans (by unfold t; linarith only [h] : y/2 ≤ 1+↑(50:ℕ)*t)
      (one_add_mul_le_pow (by linarith only [ht]) 50)
  have hp := pow_le_pow_left₀ (by linarith only [h]) hs 2
  have hq : (60:ℝ) ≤ (1042/1000:ℝ)^100 := by norm_num
  have he : 1+21/1000*y = 1042/1000*(1+t) := by unfold t; ring
  by
    rw [←pow_mul,show 50*2=100 by decide] at hp
    rw [he,mul_pow]
    exact (show 15*y^2 = 60*(y/2)^2 by ring).trans_le
      (mul_le_mul hq hp (sq_nonneg _) (by positivity))

lemma first_blocks (hx : 1 ≤ x) : rayDen x ≤ (1+21/1000*(x*(x+1)))^100 :=
  have hh : 2 ≤ x*(x+1) := by nlinarith only [hx]
  have h1 : 10*(2*x+1) ≤ 15*(x*(x+1)) := by nlinarith only [hx]
  have hp := mul_le_mul_of_nonneg_right h1 (by linarith only [hh] : 0 ≤ x*(x+1))
  le_trans (by unfold rayDen; linarith only [hp]) (grow_block hh)


lemma late_blocks (hx : 10 ≤ x) : rayDen x ≤ (1+19/100*x^2)^4 :=
  have hp : 1 ≤ x := by linarith only [hx]
  have hx0 : 0 ≤ x := by linarith only [hx]
  have ha := mul_le_mul (by linarith only [hp] : 2*x+1 ≤ 3*x)
    (by linarith only [hp] : x+1 ≤ 2*x) (by positivity) (by positivity)
  have hb := mul_le_mul_of_nonneg_left ha hx0
  have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hx 5) (pow_nonneg hx0 3)
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ 19/100*x^2)
    (le_add_of_nonneg_left zero_le_one) 4
  by
    unfold rayDen
    linarith only [hb,hc,ht,pow_nonneg hx0 3]

lemma sharp_blocks (hn : 20000 ≤ n) (hx : 1 ≤ x) (ha : 0 ≤ a)
    (ht : 17/4*(x*(x+1)) ≤ (n:ℝ)*a) :
    rayDen x ^ 2 ≤ (1+a)^n :=
  have he : 99*(n:ℝ) ≤ 20000 * (↑(n/200:ℕ):ℝ) := by
    exact_mod_cast (show 99*n ≤ 20000*(n/200) by omega)
  have h1 := mul_le_mul_of_nonneg_right he ha
  have hs : 1+21/1000*(x*(x+1)) ≤ 1+(↑(n/200:ℕ):ℝ)*a :=
    by linarith only [h1,ht, mul_nonneg (by linarith only [hx] : 0 ≤ x) (by linarith only [hx] : 0 ≤ x+1)]
  have hp : 0 ≤ x := by linarith only [hx]
  (pow_le_pow_left₀ (by unfold rayDen; positivity) (first_blocks hx) 2).trans
    (pow_block ha (Nat.mul_div_le n (2*100)) hs (by positivity))

lemma coarse_blocks (hn : 20000 ≤ n) (hx : 10 ≤ x) (ha : 0 ≤ a)
    (ht : 8/5*x^2 ≤ (n:ℝ)*a) :
    rayDen x ^ 2 ≤ (1+a)^n :=
  have he : 99*(n:ℝ) ≤ 800 * (↑(n/8:ℕ):ℝ) := by
    exact_mod_cast (show 99*n ≤ 800*(n/8) by omega)
  have h1 := mul_le_mul_of_nonneg_right he ha
  have hs : 1+19/100*x^2 ≤ 1+(↑(n/8:ℕ):ℝ)*a :=
    by linarith only [h1,ht,sq_nonneg x]
  have hp : 0 ≤ x := by linarith only [hx]
  (pow_le_pow_left₀ (by unfold rayDen; positivity) (late_blocks hx) 2).trans
    (pow_block ha (Nat.mul_div_le n (2*4)) hs (by positivity))

end
end Prism
