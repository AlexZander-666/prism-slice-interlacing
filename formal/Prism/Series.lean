import Prism.Degree
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Polynomial.Reverse

open Polynomial Finset

/-! Evaluating the actual count series at a negative point of the unit disk. -/
namespace Prism
noncomputable section

variable {f : ℤ → ℝ} {z s : ℝ} {k n : ℕ} {c : List ℕ}

def terms (f : ℤ → ℝ) (z : ℝ) (i : ℕ) : ℝ := f i * z^i

lemma poly_summable (P : ℝ[X]) (hz : ‖z‖ < 1) :
    Summable fun i : ℕ ↦ P.eval (i : ℝ) * z^i :=
  Polynomial.induction_on' (motive := fun Q ↦ Summable fun i : ℕ ↦ Q.eval (i : ℝ) * z^i) P
    (fun A B ha hb ↦ by simpa only [eval_add, add_mul] using ha.add hb)
    (fun m a ↦ by
      simpa only [eval_monomial, mul_assoc] using
        (summable_pow_mul_geometric_of_norm_lt_one m hz).mul_left a)

lemma closed_summable (hk : 0 < k) (hn : k < c.length) (hc : ∀ d ∈ c, 0 < d)
    (hz : ‖z‖ < 1) : Summable (terms (closedSeq k c) z) :=
  let ⟨P, _, he, _⟩ := ehrhart_extension hk hn hc
  (poly_summable P hz).congr fun i ↦ by simp [terms, closedSeq, he]

lemma open_nat_pos (k : ℕ) (c : List ℕ) (i : ℕ) :
    openSeq k c (↑(i+1 : ℕ) : ℤ) = (count 1 (i+1) k c : ℝ) := by
  simp [openSeq]

lemma open_summable (hk : 0 < k) (hn : k < c.length) (hc : ∀ d ∈ c, 0 < d)
    (hz : ‖z‖ < 1) : Summable (terms (openSeq k c) z) :=
  let ⟨P, _, _, he⟩ := ehrhart_extension hk hn hc
  have h := (summable_nat_add_iff 1).mpr
    ((poly_summable (P.comp (-X)) hz).mul_left ((-1 : ℝ)^(c.length-1)))
  have he' := fun i : ℕ ↦ he (i+1) (Nat.succ_pos i)
  by
    simp only [eval_comp, eval_neg, eval_X, he', ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul,
      one_pow] at h
    exact (summable_nat_add_iff 1).mp (by simpa only [terms, open_nat_pos] using h)

lemma series_shift (hf : Causal f) (hs : HasSum (terms f z) s) :
    HasSum (terms (fun t ↦ f (t-1)) z) (s*z) :=
  (hasSum_nat_add_iff' 1).mp (by
    simpa [terms, pow_succ, mul_assoc, hf (-1) neg_one_lt_zero] using hs.mul_right z)

lemma series_back (hf : Causal f) (hs : HasSum (terms f z) s) : ∀ n : ℕ,
    HasSum (terms (back n f) z) (s * (1-z)^n)
  | 0 => by simpa only [pow_zero, mul_one, show back 0 f = f from rfl] using hs
  | n+1 =>
    have ih := series_back hf hs n
    have h := ih.sub (series_shift (back_below hf n) ih)
    show HasSum (fun i : ℕ ↦ back (n+1) f i * z^i) _ from by
      simpa only [terms, back, pow_succ, ← mul_assoc, mul_sub, sub_mul, mul_one] using h

lemma series_finite (P : ℝ[X]) (z : ℝ) :
    HasSum (fun i : ℕ ↦ P.coeff i * z^i) (P.eval z) := by
  rw [eval_eq_sum_range]
  exact hasSum_sum_of_ne_finset_zero fun i hi ↦
    mul_eq_zero_of_left (coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le
      (le_of_not_gt (mt mem_range.mpr hi)))) _

lemma numerator_value (hf : Causal f) (hs : Summable (terms f z))
    (P : ℝ[X]) (h : ∀ i : ℕ, P.coeff i = back n f i) :
    (∑' i, terms f z i) * (1-z)^n = P.eval z :=
  (series_back hf hs.hasSum n).unique (by
    simpa only [h] using! series_finite P z)

lemma series_closed (hk : 0 < k) (hn : k < c.length) (hc : ∀ d ∈ c, 0 < d)
    (hz : ‖z‖ < 1) :
    (∑' i, terms (closedSeq k c) z i) * (1-z)^c.length = (numerator k c).eval z :=
  have h := numerator_dual hk hn hc
  have hcancel : ∀ t : ℤ, c.length ≤ t → back c.length (closedSeq k c) t = 0 :=
    fun t ht ↦ (h t).trans (back_below (a := 1) (f := openSeq k c)
      (fun i hi ↦ if_neg (by omega : ¬ 0 < i)) c.length _ (by omega))
  numerator_value (closed_causal _ _) (closed_summable hk hn hc hz) _
    (coeff_num (closed_causal _ _) hcancel)

lemma reflect_coeff (hk : 0 < k) (hn : k < c.length) (hc : ∀ d ∈ c, 0 < d)
    (i : ℕ) :
    (reflect c.length (numerator k c)).coeff i =
      back c.length (openSeq k c) (i : ℤ) :=
  if hi : i ≤ c.length then by
    rw [coeff_reflect, revAt_le hi, coeff_interior hk hn hc, show
      (c.length : ℤ) - ↑(c.length-i) = i by omega]
  else
    have hlt := lt_of_not_ge hi
    have hu : back c.length (openSeq k c) i = 0 :=
      by simpa only [sub_sub_cancel] using
        (numerator_dual hk hn hc (c.length-i)).symm.trans
          (back_below (closed_causal k c) c.length (c.length-i) (by omega))
    by rw [coeff_reflect, revAt_eq_self_of_lt hlt, coeff_interior hk hn hc,
      back_below (open_below hk c) _ _ (by omega), hu]

lemma series_open (hk : 2 ≤ k) (hn : 2*k ≤ c.length) (hc : ∀ d ∈ c, 0 < d)
    (hz : ‖z‖ < 1) (hne : z ≠ 0) :
    (∑' i, terms (openSeq k c) z i) * (1-z)^c.length =
      (numerator k c).eval z⁻¹ * z^c.length :=
  have hk' : 0 < k := by omega
  have hn' : k < c.length := by omega
  have hh : Causal (openSeq k c) := fun i hi ↦ if_neg (not_lt.mpr hi.le)
  have he := numerator_value hh (open_summable hk' hn' hc hz) _ (reflect_coeff hk' hn' hc)
  have hd := (normalized hk hn hc).degree
  have hr : (reflect c.length (numerator k c)).natDegree ≤ c.length :=
    natDegree_reflect_le.trans (max_le le_rfl (hd.le.trans (Nat.sub_le _ _)))
  letI := invertibleOfNonzero hne
  he.trans (by
    simpa only [reflect_reflect, eval₂_id, invOf_eq_inv] using
      (eval₂_reflect_mul_pow (RingHom.id ℝ) z c.length _ hr).symm)

end
end Prism
