import Prism.Samples
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Real
/-! E12–E15 from adjacent logarithmic slopes, including the entire unbounded tail. -/
namespace Prism
noncomputable section

variable {A : ℕ → ℝ} {r : ℕ → ℝ} {s : ℝ} {i j J : ℕ}

def slope (A : ℕ → ℝ) (i : ℕ) := log (A (i+1)) - log (A i)

structure Steps (A : ℕ → ℝ) (J : ℕ) : Prop where
  drop : ∀ i < J, 7 ≤ slope A i - slope A (i+1)
  tail : ∀ i, J ≤ i → slope A i ≤ slope A J + 1/8

lemma log_one_twentieth : -3 ≤ log (1/20) :=
  have h1 := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 3
  have h2 : 20 ≤ exp 3 :=
    le_trans (by norm_num : (20 : ℝ) ≤ 2.7182818283^3) (h1.trans_eq
      (by rw [← exp_nat_mul]; norm_num))
  have h3 := log_le_log (by norm_num) h2
  by simpa only [log_div one_ne_zero (show (20 : ℝ) ≠ 0 by norm_num), log_one,
    zero_sub, neg_le_neg_iff, log_exp] using h3


lemma Steps.anti (st : Steps A J) : StrictAntiOn (slope A) (Set.Iic J) :=
  strictAntiOn_Iic_of_succ_lt fun i hi ↦ sub_pos.mp (lt_of_lt_of_le (by norm_num) (st.drop i hi))

lemma Steps.late (st : Steps A J) (hj : j ≤ J) (hi : j ≤ i) :
    slope A i ≤ slope A j + 1/8 :=
  if h : i ≤ J then
    (st.anti.antitoneOn hj h hi).trans (le_add_of_nonneg_right (by norm_num))
  else (st.tail i (le_of_not_ge h)).trans
    (add_le_add_left (st.anti.antitoneOn hj Set.self_mem_Iic hj) _)

lemma log_weight_step (ha : ∀ i, 0 < A i) (hs : 0 < s) (i : ℕ) :
    log (weight A s (i+1)) - log (weight A s i) = slope A i + log s := by
  simp only [weight, slope, log_mul (ha _).ne' (pow_pos hs _).ne', log_pow,
    Nat.cast_add, Nat.cast_one]
  ring


lemma twentieth_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hl : log x - log y ≤ -3) : x ≤ y*(1/20) :=
  (log_le_log_iff hx (mul_pos hy (by norm_num))).mp (by
    rw [log_mul hy.ne' (by norm_num)]
    linarith only [log_one_twentieth, hl])

lemma geometric_up {W : ℕ → ℝ} (hu : ∀ i, j ≤ i → W (i+1) ≤ W i*(1/20)) (h : ℕ) :
    W (j+h) ≤ W j*(1/20)^h :=
  Nat.rec (motive := fun t ↦ W (j+t) ≤ W j*(1/20)^t) (by simp)
    (fun t ih ↦ (hu (j+t) (by omega)).trans
      ((mul_le_mul_of_nonneg_right ih (by norm_num)).trans_eq (by rw [pow_succ, mul_assoc]))) h

lemma geometric_down {W : ℕ → ℝ} (hd : ∀ i < j, W i ≤ W (i+1)*(1/20))
    (h : ℕ) (hh : h ≤ j) : W (j-h) ≤ W j*(1/20)^h :=
  Nat.rec (motive := fun t ↦ t ≤ j → W (j-t) ≤ W j*(1/20)^t) (fun _ ↦ by simp)
    (fun t ih ht ↦ (hd (j-(t+1)) (by omega)).trans
      (by simpa only [show j-(t+1)+1 = j-t by omega, pow_succ, mul_assoc] using
        mul_le_mul_of_nonneg_right (ih (by omega)) (show (0 : ℝ) ≤ 1/20 by norm_num))) h hh


lemma Steps.peak (st : Steps A J) (ha : ∀ i, 0 < A i) (hj : j < J)
    (hs : 0 < s) (hc : |log s + (slope A j + slope A (j+1))/2| ≤ 1/4) :
    Peak A s (j+1) :=
  have hw : ∀ i, 0 < weight A s i := fun i ↦ mul_pos (ha _) (pow_pos hs _)
  have hg := st.drop j hj
  have hu : ∀ i, j+1 ≤ i → weight A s (i+1) ≤ weight A s i*(1/20) :=
    fun i hi ↦ twentieth_step (hw _) (hw _) (by
      linarith only [log_weight_step ha hs i, st.late hj hi, (abs_le.mp hc).2, hg])
  have hd : ∀ i < j+1, weight A s i ≤ weight A s (i+1)*(1/20) :=
    fun i hi ↦ twentieth_step (hw i) (hw _) (by
      have hm := st.anti.antitoneOn (by show i ≤ J; omega) hj.le (Nat.le_of_lt_succ hi)
      linarith only [log_weight_step ha hs i, hm, (abs_le.mp hc).1, hg])
  ⟨hs, fun h ↦ geometric_up hu (h+1), fun h hh ↦ by
    simpa only [show j+1-1-h = j+1-(h+1) by omega] using geometric_down hd (h+1) hh⟩


/-- E14 permits a prescribed last radius shared with the phase comparison. -/
structure Radii (A : ℕ → ℝ) (J : ℕ) (r : ℕ → ℝ) : Prop extends Steps A J where
  zero : r 0 = 0
  one : r J < 1
  positive : ∀ i < J, 0 < r (i+1)
  mid : ∀ i < J, |log (r (i+1)) + (slope A i + slope A (i+1))/2| ≤ 1/4

lemma Radii.next (hr : Radii A J r) (hj : j < J) : r j < r (j+1) :=
  match j with
  | 0 => hr.zero.trans_lt (hr.positive 0 hj)
  | i+1 =>
    have hi := Nat.lt_of_succ_lt hj
    have h1 := (abs_le.mp (hr.mid i hi)).2
    have h2 := (abs_le.mp (hr.mid (i+1) hj)).1
    (log_lt_log_iff (hr.positive i hi) (hr.positive (i+1) hj)).mp (by
      linarith only [h1, h2, hr.drop i hi, hr.drop (i+1) hj])

lemma Radii.strict (hr : Radii A J r) : StrictMonoOn r (Set.Iic J) :=
  strictMonoOn_Iic_of_lt_succ fun _ h ↦ hr.next h

lemma Radii.small (hr : Radii A J r) (hi : i ≤ J) : r i < 1 :=
  (hr.strict.monotoneOn hi Set.self_mem_Iic hi).trans_lt hr.one

lemma Radii.peak (hr : Radii A J r) (ha : ∀ i, 0 < A i) (hj : 0 < j) (hjJ : j ≤ J) :
    Peak A (r j) j :=
  match j with
  | 0 => (Nat.lt_irrefl 0 hj).elim
  | i+1 => hr.toSteps.peak ha hjJ (hr.positive i hjJ) (hr.mid i hjJ)


theorem radii_of_seam (st : Steps A (J+1)) (hs : 0 < s) (hs1 : s < 1)
    (hc : |log s + (slope A J + slope A (J+1))/2| ≤ 1/4) :
    ∃ r, Radii A (J+1) r ∧ r (J+1) = s :=
  let r : ℕ → ℝ := fun
    | 0 => 0
    | i+1 => if i = J then s else exp (-(slope A i + slope A (i+1))/2)
  have he : r (J+1) = s := if_pos rfl
  have hne : ∀ i, i ≠ J → r (i+1) = exp (-(slope A i + slope A (i+1))/2) :=
    fun _ hi ↦ if_neg hi
  have hp : ∀ i < J+1, 0 < r (i+1) :=
    fun i _ ↦ if h : i = J then h.symm ▸ he.symm ▸ hs else (exp_pos _).trans_eq (hne i h).symm
  have hm : ∀ i < J+1, |log (r (i+1)) + (slope A i + slope A (i+1))/2| ≤ 1/4 :=
    fun i _ ↦ if h : i = J then by rw [h, he]; exact hc else by
      rw [hne i h, log_exp, neg_div, neg_add_cancel, abs_zero]
      norm_num
  ⟨r, ⟨st, rfl, he.trans_lt hs1, hp, hm⟩, he⟩

end
end Prism

