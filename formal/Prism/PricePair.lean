import Prism.LabelSum
open Real Finset

/-! Common labels after a single subtraction have no loss of 1/u. -/
namespace Prism
noncomputable section

variable {k l n j i : ℕ} {u A : ℝ}

def traceRow (k n : ℕ) (u : ℝ) := node n (branch (u^k)) twist

def traceDiff (k n : ℕ) (u : ℝ) (l j : ℕ) :=
  traceRow k (n+1) u l j - ((pole u (π/k)).re : ℂ) * traceRow k n u l j

lemma mean_bound {f : ℕ → ℂ} (hl : 0 < l) (h : ∀ i, i < l → ‖f i‖ ≤ A) :
    ‖(∑ i ∈ range l, f i) / l‖ ≤ A :=
  have ht := norm_sum_le_of_le (range l) (fun i hi ↦ h i (mem_range.mp hi))
  by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (Nat.cast_pos.mpr hl)]
    rw [sum_const,card_range,nsmul_eq_mul] at ht
    exact ht.trans_eq (mul_comm _ _)

lemma traceRow_bound (hu : 0 < u) (hk : 3 ≤ k) (hn : 2*k ≤ n) :
    LabelBound k (penalty k n u) (‖pole u (π/k)‖^n) (traceRow k n u) :=
  ⟨(penalty_pos hu k n).le, by positivity, fun l j hl hj hb ↦ by
    rw [traceRow,node_sum]
    exact mean_bound hl (fun _ hi ↦ atom_bound hu hk hl (by omega) hi hb hn)⟩

lemma traceDiff_sum (k l n j : ℕ) (u : ℝ) :
    traceDiff k n u l j =
      (∑ i ∈ range l, atom k l n j i u *
        (wave l (smaller k l u) i - (pole u (π/k)).re)) / l := by
  rw [traceDiff,traceRow,traceRow,node_sum,node_sum, ← mul_div_assoc,
    ← sub_div, mul_sum,←sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun i _ ↦ by rw [atom,atom,pow_succ]; ring

lemma traceDiff_bound (hu : 0 < u) (hk : 3 ≤ k) (hn : 2*k ≤ n) :
    LabelBound k (penalty k n u)
      (‖pole u (π/k)‖^n * (2*k*(pole u (π/k)).im)) (traceDiff k n u) :=
  have g := sector_level (by omega : 2 ≤ k)
  have hb := g.pole_im_pos hu
  ⟨(penalty_pos hu k n).le, by positivity, fun l j hl hj he ↦
    have hc : ∀ i, i < l → ‖wave l (smaller k l u) i - (pole u (π/k)).re‖ ≤
          2*k*(pole u (π/k)).im := fun i hi ↦
      g.shared hu (smaller_pos hu _ _) (fun h1 ↦ smaller_le hl (by omega) hu h1.le)
        (β := ray l i) (wave_smaller hu hk hl (by omega) hi)
    by
      rw [traceDiff_sum,←mul_assoc]
      exact mean_bound hl fun i hi ↦ by
        rw [norm_mul]
        exact mul_le_mul (atom_bound hu hk hl (by omega) hi he hn) (hc i hi)
          (norm_nonneg _) (mul_nonneg (pow_nonneg (penalty_pos hu _ _).le _) (by positivity))⟩


lemma traceNext_bound (hu : 0 < u) (hk : 3 ≤ k) (hn : 2*k ≤ n) :
    LabelBound k (penalty k n u) (‖pole u (π/k)‖^(n+1)) (traceRow k (n+1) u) :=
  have he := traceRow_bound hu hk (by omega : 2*k ≤ n+1)
  have ht : penalty k (n+1) u ≤ penalty k n u := by
    rw [penalty,penalty]
    apply mul_le_mul_of_nonneg_left _ (near_pos hu).le
    rw [discount,discount, Real.exp_le_exp,neg_le_neg_iff,budget,budget]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (near_pos hu).le)
      (Nat.cast_nonneg _)) (by norm_num)
  ⟨(penalty_pos hu _ _).le, he.scale, fun l j hl hj hx ↦
    (he.bound l j hl hj hx).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ he.nonneg ht j) he.scale)⟩

end
end Prism
