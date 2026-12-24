import Prism.Signs
open Finset Real

/-! Axis alignment at the samples of the limiting cyclic exponential. -/
namespace Prism

variable {a : ℕ → ℝ} {k q l : ℕ} {σ θ η : ℝ}

lemma Switch.projection_term (h : Switch a k q σ) (ht : 0 < θ)
    (hk : k * θ = π) (hl : l < k) :
    σ * a l * sin ((q - 1/2 - (l : ℝ))*θ) =
      |a l| * |sin ((q - 1/2 - (l : ℝ))*θ)| ∧ 0 < |sin ((q - 1/2 - (l : ℝ))*θ)| :=
  have he : |σ * a l| = |a l| := by rw [abs_mul, h.sign, one_mul]
  if hq : l < q then
    have hu : (l : ℝ) + 1 ≤ q := by exact_mod_cast hq
    have hs := sin_pos_of_pos_of_lt_pi (mul_pos (show 0 < q-1/2-(l : ℝ) by linarith) ht)
      ((mul_lt_mul_of_pos_right (show q-1/2-(l : ℝ) < k by
        linarith [show (q : ℝ) ≤ k by exact_mod_cast h.stop, Nat.cast_nonneg (α := ℝ) l]) ht).trans_eq hk)
    ⟨by rw [← he, abs_of_nonneg (h.left l hq), abs_of_pos hs], abs_pos.mpr hs.ne'⟩
  else
    have hu : (q : ℝ) ≤ l := Nat.cast_le.mpr (le_of_not_gt hq)
    have hs := sin_neg_of_neg_of_neg_pi_lt
      (mul_neg_of_neg_of_pos (show q-1/2-(l : ℝ) < 0 by linarith) ht)
      (by
        have h' := mul_lt_mul_of_pos_right (show -(k : ℝ) < q-1/2-(l : ℝ) by
          linarith [show (l : ℝ)+1 ≤ k by exact_mod_cast hl, Nat.cast_nonneg (α := ℝ) q]) ht
        simpa only [neg_mul, hk] using h')
    ⟨by rw [← he, abs_of_nonpos (h.right l hl (le_of_not_gt hq)), abs_of_neg hs, neg_mul_neg],
      abs_pos.mpr hs.ne⟩


lemma Switch.projection_sum (h : Switch a k q σ) (ht : 0 < θ) (hk : k * θ = π)
    (hm : 1 ≤ ∑ i ∈ range k, |a i|) :
    0 < ∑ i ∈ range k, σ * a i * sin ((q - 1/2 - (i : ℝ))*θ) :=
  have he : ∀ i ∈ range k, σ * a i * sin ((q - 1/2 - (i : ℝ))*θ) =
      |a i| * |sin ((q - 1/2 - (i : ℝ))*θ)| :=
    fun _ hi ↦ (h.projection_term ht hk (mem_range.mp hi)).1
  let ⟨j, hj, ha⟩ := (sum_pos_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp
    (zero_lt_one.trans_le hm)
  have hs := (h.projection_term ht hk (mem_range.mp hj)).2
  (sum_pos' (fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
    ⟨j, hj, mul_pos ha hs⟩).trans_eq (sum_congr rfl he).symm

lemma phase_rotation (a : ℕ → ℝ) (σ θ η : ℝ) (k q : ℕ) :
    (∑ i ∈ range k, σ * a i * sin ((q - 1/2 - (i : ℝ))*θ)) =
      σ * (sin ((q-1/2)*θ-η) * (∑ i ∈ range k, cos (η-i*θ)*a i) +
           cos ((q-1/2)*θ-η) * (∑ i ∈ range k, sin (η-i*θ)*a i)) :=
  have he : ∀ i : ℕ, (q-1/2-(i : ℝ))*θ = ((q-1/2)*θ-η)+(η-i*θ) :=
    fun _ ↦ by ring
  by
    rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [he, sin_add]; ring


lemma Switch.aligned (h : Switch a k q σ) (ht : 0 < θ) (hk : k * θ = π)
    (he : 0 ≤ η) (het : η < θ/2)
    (hm : 1 ≤ ∑ i ∈ range k, |a i|)
    (hr : 0 < ∑ i ∈ range k, cos (η-i*θ)*a i)
    (hi : ∑ i ∈ range k, sin (η-i*θ)*a i = 0) : σ = 1 :=
  have hlo : (1 : ℝ) ≤ q := by exact_mod_cast h.start
  have hhi : (q : ℝ) ≤ k := by exact_mod_cast h.stop
  have hl : 0 < (q-1/2)*θ-η := by
    linarith only [het, mul_le_mul_of_nonneg_right hlo ht.le]
  have hu : (q-1/2)*θ-η < π := by
    linarith only [ht, he, hk, mul_le_mul_of_nonneg_right hhi ht.le]
  have hs := sin_pos_of_pos_of_lt_pi hl hu
  have hp := (h.projection_sum ht hk hm).trans_eq (phase_rotation a σ θ η k q)
  have hσ : 0 < σ :=
    pos_of_mul_pos_left hp (by rw [hi, mul_zero, add_zero]; exact (mul_pos hs hr).le)
  (abs_of_pos hσ).symm.trans h.sign

end Prism

