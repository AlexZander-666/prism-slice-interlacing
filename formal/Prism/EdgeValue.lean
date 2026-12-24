import Prism.Series
import Prism.Peaks
import Prism.Target

open Polynomial Finset

/-! Signed endpoint normalization at the original point and its reciprocal. -/
namespace Prism
noncomputable section

variable {f : ℤ → ℝ} {s z : ℝ} {k a : ℕ} {c : List ℕ}

/-- Remove exactly the common initial zero block. The first retained child
    coefficient may itself be zero. -/
lemma series_offset (hf : Summable (terms f z)) (hz : z ≠ 0)
    (h : ∀ i : ℕ, i < a → f i = 0) :
    HasSum (fun i : ℕ ↦ f ↑(i+a) * z^i) ((∑' i, terms f z i) / z^a) :=
  have ht : ∑ i ∈ range a, terms f z i = 0 :=
    sum_eq_zero fun i hi ↦ mul_eq_zero_of_left (h i (mem_range.mp hi)) _
  have hr := (hasSum_nat_add_iff' a).mpr hf.hasSum
  have he : (fun i : ℕ ↦ terms f z (i+a) / z^a) = (fun i ↦ f ↑(i+a) * z^i) :=
    funext fun i ↦ by rw [terms, pow_add, ← mul_assoc, mul_div_cancel_right₀ _
      (pow_ne_zero _ hz)]
  by simpa only [ht, sub_zero, he] using hr.div_const (z^a)

/-- A value of a polynomial recovered from the convergent count series up to
    a positive scale and the specified parity. -/
structure EdgeValue (A : ℕ → ℝ) (s y : ℝ) (h : ℕ) : Prop where
  converges : Summable (fun i ↦ A i * (-s)^i)
  scale : ∃ M : ℝ, 0 < M ∧ (∑' i, A i * (-s)^i) * M = (-1 : ℝ)^h * y

lemma norm_neg_small (hp : 0 < s) (hs : s < 1) : ‖-s‖ < 1 := by
  simpa only [Real.norm_eq_abs, abs_neg, abs_of_pos hp] using hs

lemma closed_value (hk : 2 ≤ k) (hn : 2*k ≤ c.length) (hc : ∀ d ∈ c, 0 < d)
    (hp : 0 < s) (hs : s < 1) :
    EdgeValue (fun i : ℕ ↦ closedSeq k c i) s ((numerator k c).eval (-s)) 0 :=
  have hk' : 0 < k := by omega
  have hn' : k < c.length := by omega
  have hz := norm_neg_small hp hs
  ⟨closed_summable hk' hn' hc hz, (1- -s)^c.length, pow_pos (by linarith) _,
    (series_closed hk' hn' hc hz).trans (by rw [pow_zero, one_mul])⟩

lemma reciprocal_scale {T y : ℝ} {n : ℕ} (hp : 0 < s) (han : a ≤ n)
    (h : T * (1- -s)^n = y * (-s)^n) :
    T / (-s)^a * ((1- -s)^n / s^(n-a)) = (-1 : ℝ)^(n-a) * y :=
  have hx : (-s)^n = (-1 : ℝ)^(n-a) * s^(n-a) * (-s)^a := by
    rw [← mul_pow, neg_one_mul, ← pow_add, Nat.sub_add_cancel han]
  by
    rw [div_mul_div_comm, h, hx, div_eq_iff (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hp.ne'))
      (pow_ne_zero _ hp.ne'))]
    ring

lemma open_value (hk : 2 ≤ k) (hn : 2*k ≤ c.length) (hc : ∀ d ∈ c, 0 < d)
    (hp : 0 < s) (hs : s < 1) (ha : a ≤ c.length ⌈/⌉ k) :
    EdgeValue (fun i : ℕ ↦ openSeq k c ↑(i+a)) s ((numerator k c).eval (-s)⁻¹)
      (c.length-a) :=
  have hk' : 0 < k := by omega
  have hn' : k < c.length := by omega
  have hz := norm_neg_small hp hs
  have hne := neg_ne_zero.mpr hp.ne'
  have hlo : ∀ i : ℕ, i < a → openSeq k c i = 0 :=
    fun i hi ↦ open_below hk' c i (Int.ofNat_lt.mpr (hi.trans_le ha))
  have he := series_offset (open_summable hk' hn' hc hz) hne hlo
  have han := ha.trans (codegree_bounds hk hn).2.1
  ⟨he.summable, (1- -s)^c.length / s^(c.length-a),
    div_pos (pow_pos (by linarith) _) (pow_pos hp _),
    (congrArg (· * ((1- -s)^c.length / s^(c.length-a))) he.tsum_eq).trans
      (reciprocal_scale hp han (series_open hk hn hc hz hne))⟩

variable {A B R : ℕ → ℝ} {G F : ℝ} {h j : ℕ}

lemma EdgeValue.oriented_sum (hv : EdgeValue A s F h) (j : ℕ) :
    HasSum (oriented A s j) ((-1 : ℝ)^j * ∑' i, A i * (-s)^i) :=
  hv.converges.hasSum.mul_left _

lemma EdgeValue.at_zero (hv : EdgeValue A s F h) (j : ℕ) (hz : F = 0) :
    ∑' i, oriented A s j i = 0 :=
  let ⟨_, hM, he⟩ := hv.scale
  have hv0 := (mul_eq_zero.mp (he.trans (mul_eq_zero_of_right _ hz))).resolve_right hM.ne'
  (hv.oriented_sum j).tsum_eq.trans (mul_eq_zero_of_right _ hv0)

lemma EdgeValue.oriented_positive (hv : EdgeValue A s F h)
    (ht : 0 < ∑' i, oriented A s j i) : 0 < (-1 : ℝ)^(j+h) * F :=
  let ⟨M, hM, he⟩ := hv.scale
  have h1 := mul_pos (ht.trans_eq (hv.oriented_sum j).tsum_eq) hM
  by simpa only [mul_assoc, he, pow_add] using h1

/-- A signed tail comparison at one mother root implies the correct polynomial
    sign, with the appropriate parity shift at the reciprocal end. -/
theorem edge_comparison {h' : ℕ} {x : ℝ} (hf : EdgeValue A s F h)
    (hg : EdgeValue B s G h') (hw : ∀ i, B i = A i * R i)
    (hd : GapData (oriented A s (j+1)) R x j) (hz : F = 0) :
    0 < (-1 : ℝ)^(j+1+h') * G :=
  have he : oriented B s (j+1) = fun i ↦ oriented A s (j+1) i * R i :=
    funext fun i ↦ by simp only [oriented, hw, mul_assoc, mul_comm (R i)]
  have hb : Summable fun i ↦ oriented A s (j+1) i * R i :=
    he ▸ (hg.oriented_sum (j+1)).summable
  hg.oriented_positive (j := j+1) (he.symm ▸
    hd.child_pos (hf.oriented_sum (j+1)).summable hb (hf.at_zero _ hz))

end
end Prism
