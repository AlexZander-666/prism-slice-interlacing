import Prism.GeoTail

open Finset

/-! Passing from common comparison radii to bounds at a parent root. -/
namespace Prism
noncomputable section

def weight (A : ℕ → ℝ) (r : ℝ) (i : ℕ) := A i * r^i

/-- Dominance of the j-th summand at a common radius. -/
structure Peak (A : ℕ → ℝ) (r : ℝ) (j : ℕ) : Prop where
  positive : 0 < r
  up : ∀ h : ℕ, weight A r (j+(h+1)) ≤ weight A r j * (1/20)^(h+1)
  down : ∀ h < j, weight A r (j-1-h) ≤ weight A r j * (1/20)^(h+1)

variable {A : ℕ → ℝ} {r s : ℝ} {j : ℕ}

lemma peak_up_move (ha : ∀ i, 0 ≤ A i) (hp : Peak A r j)
    (hs : 0 ≤ s) (hsr : s ≤ r) (h : ℕ) :
    weight A s (j+(h+1)) ≤ weight A s j * (1/20)^(h+1) :=
  have hb := hp.up h
  have aux : A (j+(h+1)) * r^(h+1) ≤ A j * (1/20)^(h+1) :=
    le_of_mul_le_mul_right (by
      simpa only [weight, pow_add, mul_assoc, mul_comm (r^j)] using hb) (pow_pos hp.positive j)
  have hh := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsr (h+1)) (ha _)).trans aux
  by simpa only [weight, pow_add, mul_assoc, mul_comm (s^j)] using
    mul_le_mul_of_nonneg_right hh (pow_nonneg hs j)

lemma peak_down_move (ha : ∀ i, 0 ≤ A i) (hp : Peak A r j)
    (hrs : r ≤ s) (h : ℕ) (hj : h < j) :
    weight A s (j-1-h) ≤ weight A s j * (1/20)^(h+1) :=
  have hb := hp.down h hj
  have hi : j-1-h+(h+1) = j := by omega
  have hr : r^j = r^(j-1-h)*r^(h+1) :=
    (congrArg (r^·) hi.symm).trans (pow_add _ _ _)
  have hs : s^j = s^(j-1-h)*s^(h+1) :=
    (congrArg (s^·) hi.symm).trans (pow_add _ _ _)
  have aux : A (j-1-h) ≤ A j * (r^(h+1)*(1/20)^(h+1)) :=
    le_of_mul_le_mul_right (by
      simpa only [weight, hr, mul_assoc, mul_comm (r^(j-1-h))] using hb)
      (pow_pos hp.positive (j-1-h))
  have hh := aux.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.positive.le hrs _) (by positivity)) (ha _))
  by simpa only [weight, hs, mul_assoc, mul_comm (s^(j-1-h))] using
    mul_le_mul_of_nonneg_right hh (pow_nonneg (hp.positive.le.trans hrs) (j-1-h))

def oriented (A : ℕ → ℝ) (s : ℝ) (i h : ℕ) :=
  (-1 : ℝ)^i * (A h * (-s)^h)

lemma oriented_abs (ha : ∀ i, 0 ≤ A i) (hs : 0 ≤ s) (i h : ℕ) :
    |oriented A s i h| = weight A s h := by
  simp only [oriented, weight, abs_mul, abs_one, one_pow, one_mul,
    abs_of_nonneg (ha h), abs_pow, abs_neg, abs_of_nonneg hs]

lemma oriented_self (A : ℕ → ℝ) (s : ℝ) (j : ℕ) :
    oriented A s j j = weight A s j := by
  rw [oriented, weight, mul_left_comm, ← mul_pow, neg_one_mul, neg_neg]

lemma oriented_prior (A : ℕ → ℝ) (s : ℝ) (j : ℕ) :
    oriented A s (j+1) j = -weight A s j := by
  rw [← oriented_self, oriented, oriented, pow_succ, mul_neg_one, neg_mul]

/-- The first left radius is a sentinel, so no hypothesis there is needed. -/
lemma gap_above {b : ℝ} (ha : ∀ i, 0 ≤ A i) (hb : Peak A b (j+1))
    (hs : 0 < s) (hsb : s ≤ b) (h : ℕ) :
    |oriented A s (j+1) (h+(j+2))| ≤ oriented A s (j+1) (j+1)*(1/20)*(1/20)^h := by
  simpa only [oriented_abs ha hs.le, oriented_self, show h+(j+2) = j+1+(h+1) by omega,
    pow_succ', mul_assoc] using peak_up_move ha hb hs.le hsb h

lemma gap_below (ha : ∀ i, 0 ≤ A i) (hr : 0 < j → Peak A r j)
    (hs : 0 < s) (hrs : r ≤ s) (h : ℕ) (hj : h < j) :
    |oriented A s (j+1) (j-1-h)| ≤ -oriented A s (j+1) j*(1/20)*(1/20)^h := by
  simpa only [oriented_abs ha hs.le, oriented_prior, neg_neg, pow_succ', mul_assoc]
    using peak_down_move ha (hr (Nat.zero_le h |>.trans_lt hj)) hrs h hj

/-- Turn the adjacent difference, its global Lipschitz bound and the two
    radii into the hypotheses for the infinite signed comparison. -/
theorem gap_of_peaks {b x : ℝ} {R : ℕ → ℝ} (ha : ∀ i, 0 < A i)
    (hr : 0 < j → Peak A r j) (hb : Peak A b (j+1))
    (hs : 0 < s) (hrs : r ≤ s) (hsb : s ≤ b) (hx : 0 < x)
    (hinc : 9/10 ≤ x * (R (j+1) - R j))
    (hlip : ∀ i : ℕ, x * |R i - R j| ≤ 2 * |(i : ℝ) - j|) :
    GapData (oriented A s (j+1)) R x j :=
  have hnn := fun i ↦ (ha i).le
  have hw := fun i ↦ mul_pos (ha i) (pow_pos hs i)
  ⟨hx, (oriented_self A s (j+1)).symm ▸ hw (j+1),
    (oriented_prior A s j).trans_le (neg_nonpos.mpr (hw j).le),
    gap_above hnn hb hs hsb, gap_below hnn hr hs hrs, hinc,
    fun h ↦ by
      rw [abs_mul, abs_of_pos hx]
      exact (hlip _).trans_eq (by
        rw [show (↑(h+(j+2)) : ℝ)-j = h+2 by push_cast; ring, abs_of_pos (by positivity)]),
    fun h hh ↦ by
      rw [abs_mul, abs_of_pos hx]
      exact (hlip _).trans_eq (by
        rw [abs_sub_comm, Nat.cast_sub (show h ≤ j-1 by omega),
          Nat.cast_sub (show 1 ≤ j by omega), Nat.cast_one,
          show (j : ℝ)-(j-1-h) = h+1 by ring, abs_of_pos (by positivity)])⟩

end
end Prism
