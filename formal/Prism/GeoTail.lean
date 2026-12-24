import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Finset

/-! Exact two-sided bounds at an arbitrary index of an infinite series. -/
namespace Prism
noncomputable section

variable {q A B : ℝ} {u : ℕ → ℝ} {j : ℕ}

lemma geo_sum (hq : 0 ≤ q) (hr : q < 1) (A : ℝ) :
    HasSum (fun h : ℕ ↦ A * q * q^h) (A*q*(1-q)⁻¹) :=
  (hasSum_geometric_of_lt_one hq hr).mul_left _

lemma geo_tail (hq : 0 ≤ q) (hr : q < 1) (hu : ∀ h, |u h| ≤ A * q * q^h) :
    |∑' h, u h| ≤ A*q*(1-q)⁻¹ :=
  have hg := geo_sum hq hr A
  have hn : ∀ h, ‖u h‖ ≤ A*q*q^h := fun h ↦ (Real.norm_eq_abs _).trans_le (hu h)
  have hs := Summable.of_nonneg_of_le (fun i ↦ norm_nonneg (u i)) hn hg.summable
  (Real.norm_eq_abs _).symm.trans_le ((norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum hn hg.summable).trans_eq hg.tsum_eq))

lemma geo_head (hq : 0 ≤ q) (hr : q < 1) (hB : 0 ≤ B)
    (hu : ∀ h < j, |u (j-1-h)| ≤ B*q*q^h) :
    |∑ i ∈ range j, u i| ≤ B*q*(1-q)⁻¹ :=
  have hg := geo_sum hq hr B
  have h := sum_le_sum fun h hh ↦ hu h (mem_range.mp hh)
  have hle := hg.summable.sum_le_tsum (range j)
    (fun h _ ↦ mul_nonneg (mul_nonneg hB hq) (pow_nonneg hq h))
  (congrArg abs (sum_range_reflect u j)).symm.trans_le
    ((abs_sum_le_sum_abs _ _).trans (h.trans (hle.trans_eq hg.tsum_eq)))

/-- Strip out two adjacent heads, keeping all signed terms on both sides. -/
theorem two_sided (hs : Summable u) (hq : 0 ≤ q) (hr : q < 1) (hB : 0 ≤ B)
    (hu : ∀ h, |u (h+(j+2))| ≤ A*q*q^h)
    (hv : ∀ h < j, |u (j-1-h)| ≤ B*q*q^h) :
    |(∑' i, u i) - u j - u (j+1)| ≤ (A+B)*q*(1-q)⁻¹ :=
  have h1 := geo_tail (u := fun h ↦ u (h+(j+2))) hq hr hu
  have h2 := geo_head hq hr hB hv
  by
    rw [← hs.sum_add_tsum_nat_add (j+2), sum_range_succ, sum_range_succ]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp h1).1, (abs_le.mp h2).1],
      by linarith only [(abs_le.mp h1).2, (abs_le.mp h2).2]⟩

/-- A one-step change linear in the distance loses only a factor two in the
    geometric base. The marked differences have already been multiplied by x. -/
lemma geo_weight {y r c A : ℝ} {h : ℕ} (hy : |y| ≤ A*(1/20)*(1/20)^h)
    (hc : 0 ≤ c) (hr : |r| ≤ 2*c*(h+1)) :
    |y*r| ≤ (c*A)*(1/10)*(1/10)^h :=
  have hpow : (h : ℝ)+1 ≤ 2^h := by exact_mod_cast (Nat.lt_two_pow_self (n := h))
  have hrr := hr.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  calc
    |y*r| = |y| * |r| := abs_mul _ _
    _ ≤ A*(1/20)*(1/20)^h * (2*c*2^h) :=
      mul_le_mul hy hrr (abs_nonneg _) ((abs_nonneg _).trans hy)
    _ = (c*A)*(1/10)*(1/10)^h := by
      rw [mul_mul_mul_comm (A*(1/20)) ((1/20)^h),
        ← mul_pow, show (1/20 : ℝ)*2 = 1/10 by norm_num]
      ring

/-- The local information provided by two consecutive dominant circles. The
    sign of u is oriented so that coefficient j+1 is positive. -/
structure GapData (u R : ℕ → ℝ) (x : ℝ) (j : ℕ) : Prop where
  scale : 0 < x
  head : 0 < u (j+1)
  prior : u j ≤ 0
  above : ∀ h : ℕ, |u (h+(j+2))| ≤ u (j+1)*(1/20)*(1/20)^h
  below : ∀ h < j, |u (j-1-h)| ≤ (-u j)*(1/20)*(1/20)^h
  diff : 9/10 ≤ x*(R (j+1)-R j)
  right : ∀ h : ℕ, |x*(R (h+(j+2))-R j)| ≤ 2*((h : ℝ)+2)
  left : ∀ h < j, |x*(R (j-1-h)-R j)| ≤ 2*((h : ℝ)+1)

variable {R : ℕ → ℝ} {x : ℝ}

lemma GapData.balance (h : GapData u R x j) (hu : Summable u) (hz : ∑' i, u i = 0) :
    -u j ≤ 10/9 * u (j+1) :=
  have h1 := two_sided hu (by norm_num) (by norm_num) (neg_nonneg.mpr h.prior) h.above h.below
  by linarith only [hz, (abs_le.mp h1).2]

lemma GapData.centered (h : GapData u R x j) (hu : Summable u) (hz : ∑' i, u i = 0)
    (hs : Summable fun i ↦ u i * (x * (R i - R j))) :
    0 < ∑' i, u i * (x * (R i - R j)) :=
  have h1 := h.balance hu hz
  have h2 := two_sided (j := j) (A := 2 * u (j+1)) (B := 1 * (-u j)) (q := 1/10)
    hs (by norm_num) (by norm_num) (by linarith only [h.prior])
    (fun i ↦ geo_weight (h.above i) (by norm_num) (by
      linarith only [h.right i, Nat.cast_nonneg (α := ℝ) i]))
    (fun i hi ↦ geo_weight (h.below i hi) (by norm_num) (by linarith only [h.left i hi]))
  have h3 := mul_le_mul_of_nonneg_left h.diff h.head.le
  by
    simp only [sub_self, mul_zero, sub_zero] at h2
    linarith only [h1, h3, h.head, (abs_le.mp h2).1]

/-- E5. At a parent zero the oriented, genuinely weighted child series is
    strictly positive. This statement includes arbitrarily large x. -/
theorem GapData.child_pos (h : GapData u R x j) (hu : Summable u)
    (hv : Summable fun i ↦ u i * R i) (hz : ∑' i, u i = 0) :
    0 < ∑' i, u i * R i :=
  have hs := ((hv.hasSum.sub (hu.hasSum.mul_right (R j))).mul_left x)
  have he : (fun i ↦ x * (u i * R i - u i * R j)) =
      fun i ↦ u i * (x * (R i - R j)) :=
    funext fun i ↦ by ring
  by
    rw [hz, zero_mul, sub_zero, he] at hs
    exact pos_of_mul_pos_right ((h.centered hu hz hs.summable).trans_eq hs.tsum_eq) h.scale.le

end
end Prism
