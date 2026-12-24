import Prism.FullDiscount
open Metric Real Finset
namespace Prism
noncomputable section
variable {x u y r B D : ℝ} {k n m l j s i p : ℕ} {v w c : List ℕ} {inv : Bool}
variable {N : ℕ} {P Q z t : ℂ}

def rawTag (k N : ℕ) (u : ℝ) (s j : ℕ) :=
  if k-s = 0 then 0 else traceRow k N u (k-s) j

def omitTag (k N : ℕ) (u : ℝ) (s j : ℕ) :=
  if s ≤ coreH k then farMean k (k-s) N j u else rawTag k N u s j

lemma Thin.long_mean (g : Thin k n u) (hs : coreH k < s) (hj : j ≤ s) (hn : n ≤ N) :
    ‖rawTag k N u s j‖ ≤ toll (aspect k n) ^ s * ‖pole u (π/k)‖ ^ N := by
  rw [rawTag]
  split
  next => rw [norm_zero];exact mul_nonneg (pow_nonneg g.huge.toll_pos.le _) (by positivity)
  next he =>
    have hl : 0 < k-s := by omega
    rw [traceRow,node_sum]
    apply mean_bound hl
    intro i hi
    rw [atom_abs g.pos]
    rcases le_total u 1 with hu|hu
    · exact g.long_left hu hl (by omega) hi (by omega) hn j
    · exact g.long_right hu hl (by omega) hi (by omega) hn hj

lemma Thin.short_price (g : Thin k n u) (hs : s ≤ coreH k) (hn : n ≤ N) :
    exp (-(N:ℝ)) ≤ exp (-(coreH k:ℝ)) * (exp 1 * toll (aspect k n))^s := by
  have hh : (coreH k:ℝ) ≤ k := by
    have h0 := g.frame.scale.fit.trans g.frame.scale.high
    unfold coreH
    linarith only [h0,Nat.cast_nonneg (α:=ℝ) (cut (coreR k))]
  have hp := (Nat.cast_le.mpr hs).trans hh
  have hl := mul_le_mul_of_nonneg_left (show 500*log (aspect k n) ≤ aspect k n-1 by linarith only [g.huge.log_tiny,g.huge.hi])
    (Nat.cast_nonneg (α:=ℝ) s)
  have hr := mul_le_mul_of_nonneg_right hp (show 0 ≤ aspect k n-1 from sub_nonneg.mpr g.huge.one)
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hn
  rw [toll,one_div,← exp_log (pow_pos g.huge.pos 500),←exp_neg,log_pow,←exp_add,
    ←exp_nat_mul,←exp_add,exp_le_exp]
  norm_num
  linarith only [hh,hp,hl,hr,ht,g.large.recover,Nat.cast_nonneg (α:=ℝ) s]

lemma Thin.long_price (g : Thin k n u) (hs : coreH k < s) :
    toll (aspect k n)^s ≤ exp (-(coreH k:ℝ)) * (exp 1 * toll (aspect k n))^s := by
  rw [mul_pow,←mul_assoc,←exp_nat_mul,←exp_add]
  exact le_mul_of_one_le_left (pow_nonneg g.huge.toll_pos.le _)
    (one_le_exp_iff.mpr (by linarith only [Nat.cast_lt (α:=ℝ) |>.mpr hs]))

lemma Thin.omit_bound (g : Thin k n u) (hn : n ≤ N) (s j : ℕ) (hj : j ≤ s) :
    ‖omitTag k N u s j‖ ≤ (‖pole u (π/k)‖^N * exp (-(coreH k:ℝ))) *
      (exp 1 * toll (aspect k n))^s := by
  rw [omitTag,mul_assoc,mul_comm (‖_‖^N)]
  split
  next hs =>
    exact (g.far_mean hs hj hn).trans
      (mul_le_mul_of_nonneg_right (g.short_price hs hn) (by positivity))
  next hs =>
    exact (g.long_mean (lt_of_not_ge hs) hj hn).trans
      (mul_le_mul_of_nonneg_right (g.long_price (lt_of_not_ge hs)) (by positivity))


end
end Prism

