import Prism.Good
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {z y : E} {f : E → ℂ} {a : ℕ → E} {F G : E → ℂ⟦X⟧}
variable {v w : List ℕ} {c h m n : ℕ} {R x u : ℝ}

variable {d p M : ℝ}

structure Rate (v : List ℕ) (R p M : ℝ) (m : ℕ) : Prop where
  positive : ∀ i ∈ v, 0 < i
  large : 8 ≤ m
  small : 12*M ≤ m
  pay : (v.length:ℝ) * (32*p) ≤ M
  budget : M ≤ dust*R
  fit : 8*(m:ℝ) ≤ R

lemma Rate.drop (r : Rate v R p M m) (hp : 0 ≤ p) (c : ℕ) :
    Rate (v.erase c) R p M m :=
  have he : (v.erase c).length ≤ v.length := List.length_erase_le
  ⟨fun i hi ↦ r.positive i (List.mem_of_mem_erase hi),r.large,r.small,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (by positivity)).trans r.pay,
      r.budget,r.fit⟩

omit [NormedSpace ℂ E] in
lemma Rate.space (r : Rate v R p M m) : spare R (0:E) m (3/4) := by
  rw [spare,norm_zero]
  linarith only [r.fit]

lemma Profile.good (b : Profile f a R p) (r : Rate v R p M m) (hf : f 0 = 0) :
    Good (zed f a v 0) m M := by
  refine ⟨by rw [zed_constant f a r.positive,hf,Complex.exp_zero],
    r.large,r.small,b.stock_at r.positive (r.space.inside b.pos (by norm_num)) hf r.pay,?_⟩
  apply stock_drift
  intro i hi
  have ht := r.large
  exact b.sharp_drift r.positive r.pay r.budget (r.space.down (by omega))

lemma Profile.picked (b : Profile f a R p) (r : Rate v R p M m) (hc : c ∈ v) :
    stock (X^c * pick f a v 0 c) m ≤ 12*p := by
  have hp := b.fee
  have h0 := r.positive c hc
  by_cases hh : c ≤ m
  · have hq := b.pick_major r.positive (by norm_num : (0:ℝ)<3/4)
      (r.space (E:=E)) hc hh (fun j _ ↦ b.spun
        (r.drop hp.le c).positive ((r.drop hp.le c).pay.trans r.budget) j)
    rw [show (4:ℝ)*(3/4)=3 by norm_num] at hq
    have hu := stock_three (F:=pick f a v 0 c) (m:=m-c) (M:=2*((16*p)^c/16))
      fun i hi ↦ (hq i hi).trans (mul_le_of_le_one_right hq.nonneg (curve_le _))
    rw [stock_shift _ hh]
    have ht := pow_le_pow_of_le_one (by positivity : 0 ≤ 32*p)
      (by linarith only [b.low]) h0
    rw [pow_one,show 32*p=2*(16*p) by ring,mul_pow] at ht
    linarith only [ht,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (2:ℝ)^c)]
  · rw [stock_absent _ (by omega)]
    positivity

end
end Prism

