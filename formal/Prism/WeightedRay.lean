import Prism.RayConstants
open Real Finset

/-! Absorb the possible complex-amplitude growth before summing rays. -/
namespace Prism
noncomputable section

variable {x a b N L r : ℝ} {n : ℕ}

def rayLog (L x : ℝ) := (2*x+1)^2/(1000000*L)

lemma rayLog_control (hL : 1 ≤ L) (hN : L ≤ N) (hx : 1 ≤ x) (hl : x ≤ L) :
    0 ≤ rayLog L x ∧ 1000 * rayLog L x ≤ x^2 ∧ 1000 * rayLog L x ≤ N :=
  have hp : 0 < L := by linarith only [hL]
  have hx' : 0 ≤ x := by linarith only [hx]
  have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ 2*x+1)
    (by linarith only [hx] : 2*x+1 ≤ 3*x) 2
  have h2 : 1000 * rayLog L x * L ≤ x^2 := by
    unfold rayLog
    field_simp
    linarith only [h1,sq_nonneg x]
  have h3 : 0 ≤ rayLog L x := by unfold rayLog;positivity
  have ht := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 1000*rayLog L x)
  have hu := pow_le_pow_left₀ hx' hl 2
  ⟨h3,by linarith only [h2,ht],(le_of_mul_le_mul_right
    (by linarith only [h2,hu] : 1000 * rayLog L x * L ≤ L*L) hp).trans hN⟩

lemma absorb_log (hN : 0 < N) (hb : 0 ≤ b) (hr : 0 ≤ r) (ht : 1000*r ≤ N)
    (hs : 1000*r ≤ x^2) (ha : b + (x^2+b)/250 ≤ N*a) :
    exp (2*r/N) * (1+b/N) ≤ 1+a :=
  have hh : 4*r/N ≤ 1 := (div_le_one hN).mpr (by linarith only [hr,ht])
  have hu := exp_scale (by positivity : 0 ≤ 4*r/N) hh
  have h1 : 2*r/N = 4*r/N/2 := by ring
  have he : 4*r/N ≤ 1/250 := (div_le_iff₀ hN).mpr (by linarith only [ht])
  have h2 := mul_le_mul_of_nonneg_right he hb
  have h3 : (1+4*r/N)*(1+b/N) ≤ 1+a := by
    apply le_of_mul_le_mul_right _ hN
    rw [mul_assoc,add_mul _ (b/N),one_mul,div_mul_cancel₀ _ hN.ne',
      mul_add,add_mul _ (4*r/N),div_mul_cancel₀ _ hN.ne']
    linarith only [h2,ha,hs]
  by rw [h1]; exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans h3


lemma weighted_block (hn : 0 < n) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (ht : 1000*r ≤ n) (hs : 1000*r ≤ x^2) (ha : b+(x^2+b)/250 ≤ n*a)
    (hy : rayDen x ^ 2 ≤ (1+b/n)^n) :
    (rayDen x * exp r)^2 ≤ (1+a)^n :=
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ exp (2*r/n)*(1+b/n))
    (absorb_log hp hb hr ht hs ha) n
  by
    rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hp.ne',two_mul r,Real.exp_add] at hh
    rw [mul_pow, sq (exp r),mul_comm]
    exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans hh

lemma weighted_sharp (hn : 20000 ≤ n) (hx : 1 ≤ x)
    (hL : 1 ≤ L) (hN : L ≤ n) (hl : x ≤ L)
    (ha : 43/10*(x*(x+1)) ≤ n*a) :
    (rayDen x * exp (rayLog L x))^2 ≤ (1+a)^n :=
  have ⟨hr,hs,ht⟩ := rayLog_control hL hN hx hl
  have hp : 0 ≤ x := by linarith only [hx]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  weighted_block (by omega) (by positivity : 0 ≤ 17/4*(x*(x+1))) hr ht hs
    (by linarith only [ha,hp,sq_nonneg x]) (sharp_blocks hn hx (by positivity)
      (by rw [mul_div_cancel₀ _ hn']))

lemma weighted_coarse (hn : 20000 ≤ n) (hx : 10 ≤ x)
    (hL : 1 ≤ L) (hN : L ≤ n) (hl : x ≤ L)
    (ha : 17/10*x^2 ≤ n*a) :
    (rayDen x * exp (rayLog L x))^2 ≤ (1+a)^n :=
  have hh : 1 ≤ x := by linarith only [hx]
  have ⟨hr,hs,ht⟩ := rayLog_control hL hN hh hl
  have hn' : (n:ℝ) ≠ 0 := by positivity
  weighted_block (by omega) (by positivity : 0 ≤ 8/5*x^2) hr ht hs
    (by linarith only [ha,sq_nonneg x]) (coarse_blocks hn hx (by positivity)
      (by rw [mul_div_cancel₀ _ hn']))

end
end Prism
