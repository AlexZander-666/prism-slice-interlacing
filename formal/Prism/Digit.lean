import Prism.Series
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
open Finset Complex

/-! A backward difference on a sampled free fibre is exactly an upper cap.
    This gives a finite form of the rational filter valid even outside the unit disk. -/
namespace Prism
noncomputable section

variable {l j n : ℕ} {z : ℂ} {f : ℤ → ℝ}

def digit (l n : ℕ) : ℤ → ℝ := mixed 0 1 (List.replicate n (l-1)) 0

lemma back_step (f : ℤ → ℝ) : ∀ (b : ℕ) (t : ℤ),
    back b (fun m ↦ f m - f (m-1)) t = back (b+1) f t
  | 0, _ => rfl
  | b+1, t => by rw [back, back_step f b, back_step f b, ← back]

lemma cap_back (hl : 0 < l) (j : ℕ) : ∀ (b r : ℕ) (t : ℤ),
    back b (fun m ↦ mixed 0 1 (List.replicate r (l-1)) b (m*l-j)) t =
      digit l (b+r) (t*l-j)
  | 0, r, _ => by simp only [back, zero_add, digit]
  | b+1, r, t =>
    have hs : (fun m : ℤ ↦ mixed 0 1 (List.replicate (r+1) (l-1)) b (m*l-j)) =
        (fun m : ℤ ↦ mixed 0 1 (List.replicate r (l-1)) (b+1) (m*l-j) -
          mixed 0 1 (List.replicate r (l-1)) (b+1) ((m-1)*l-j)) := by
      funext m
      rw [List.replicate_succ, mixed_cons (by decide : 0 ≤ 1), one_mul, Nat.sub_zero,
        Nat.sub_add_cancel hl, Nat.cast_zero, sub_zero, sub_mul, one_mul, sub_right_comm]
    have hh := cap_back hl j b (r+1) t
    by rw [hs, back_step, ← add_assoc, Nat.add_right_comm b r 1] at hh; exact hh


def zTerms (f : ℤ → ℝ) (z : ℂ) (m : ℕ) := (f m : ℂ) * z^m

lemma zTerms_shift {a : ℂ} (hf : Causal f) (hs : HasSum (zTerms f z) a) (j : ℕ) :
    HasSum (zTerms (fun t ↦ f (t-j)) z) (a*z^j) :=
  have hz : ∀ i ∈ range j, zTerms (fun t ↦ f (t-j)) z i = 0 := fun i hi ↦
    have h := mem_range.mp hi
    by rw [zTerms, hf _ (by omega), ofReal_zero, zero_mul]
  (hasSum_nat_add_iff' j).mp (by
    rw [sum_eq_zero hz, sub_zero]
    simpa only [zTerms, Nat.cast_add, add_sub_cancel_right, pow_add, mul_assoc] using
      hs.mul_right (z^j))

lemma digit_step (hl : 0 < l) (n : ℕ) (t : ℤ) :
    digit l (n+1) t = ∑ i ∈ range l, digit l n (t-i) :=
  have hh : box 0 1 (l-1) = range l := by
    ext i
    rw [mem_box, mem_range, one_mul]
    omega
  by simp only [digit, List.replicate_succ, mixed, ways_cons, hh, Nat.cast_sum]

lemma digit_sum (hl : 0 < l) (z : ℂ) : ∀ n : ℕ,
    HasSum (zTerms (digit l n) z) ((∑ i ∈ range l, z^i)^n)
  | 0 =>
    have h : zTerms (digit l 0) z = fun i : ℕ ↦ if i = 0 then (1:ℂ) else 0 := by
      funext i
      by_cases hi : i = 0 <;> simp [zTerms, digit, mixed, ways, fibre, hi]
    by rw [h, pow_zero]; exact hasSum_ite_eq _ _
  | n+1 =>
    have hd : Causal (digit l n) := mixed_causal _ _ _ _
    have ht := hasSum_sum (s := range l) (fun i _ ↦ zTerms_shift hd (digit_sum hl z n) i)
    by
      rw [← mul_sum, ← pow_succ] at ht
      exact ht.congr_fun fun i ↦ by simp only [zTerms, digit_step hl, ofReal_sum, sum_mul]


lemma digit_lift (hl : 0 < l) (n j : ℕ) (z : ℂ) (hz : z ≠ 1) :
    HasSum (zTerms (fun t ↦ digit l n (t-j)) z)
      (z^j * (1-z)⁻¹^n * (1-z^l)^n) :=
  have h : Causal (digit l n) := mixed_causal _ _ _ _
  have hz' := sub_ne_zero.mpr (Ne.symm hz)
  have he : (∑ i ∈ range l, z^i) = (1-z^l) * (1-z)⁻¹ := by
    rw [← geom_sum_mul_neg, mul_inv_cancel_right₀ hz']
  have hs := zTerms_shift h (digit_sum hl z n) j
  by rw [he, mul_pow] at hs; convert hs using 1; ring

end
end Prism
