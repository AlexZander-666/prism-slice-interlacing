import Prism.Switch

open Finset Real

/-! The direction of the derivative and the imaginary projection cannot agree
    near a zero. The estimates retain an explicit lower bound. -/
namespace Prism
noncomputable section

variable {a w z : ℕ → ℝ} {k q : ℕ} {σ e c X Y Z : ℝ}

structure RatioOrder (z : ℕ → ℝ) (k : ℕ) (c e : ℝ) : Prop where
  gap : ∀ i, i+1 < k → 2*c ≤ z i - z (i+1)
  negative : ∀ i, 0 < i → i < k → z i ≤ -2*c
  size : ∀ i < k, -(1/e) ≤ z i
  small : 0 < c
  bounded : c ≤ 1

lemma RatioOrder.separate (h : Switch a k q σ) (hk : 2 ≤ k)
    (he : 0 < e) (he1 : e ≤ 1) (hw : ∀ l < k, e ≤ w l)
    (hm : 1 ≤ ∑ i ∈ range k, |a i|) (hz : RatioOrder z k c e)
    (hx : X = ∑ i ∈ range k, w i * a i)
    (hy : Y = ∑ i ∈ range k, z i * w i * a i) :
    ∃ B, 0 < B ∧ B*e ≤ 2 ∧ c * e ≤ σ * (Y + B * X) :=
  let ⟨b, hb, hb', g⟩ := negative_cut h.start h.stop hk hz.gap hz.small hz.negative hz.size
  have hh : -b * e ≤ 2 :=
    calc
      _ ≤ (1/e+c)*e := mul_le_mul_of_nonneg_right (neg_le.mp hb) he.le
      _ = 1+c*e := by rw [add_mul, div_mul_cancel₀ _ he.ne']
      _ ≤ 2 := by linarith only [mul_le_one₀ hz.bounded he.le he1]
  ⟨-b, neg_pos.mpr hb', hh, by
    simpa only [hx, hy, neg_mul, ← sub_eq_add_neg] using h.weighted g hz.small.le hw he.le hm⟩


lemma signed_small {B : ℝ} (hb : 0 < B) (hbe : B*e ≤ 2)
    (hs : |σ| = 1) (hx : |X| ≤ e^3) : |σ * (B * X)| ≤ 2 * e^2 :=
  calc
    _ = B * |X| := by rw [abs_mul, hs, one_mul, abs_mul, abs_of_pos hb]
    _ ≤ B * e^3 := mul_le_mul_of_nonneg_left hx hb.le
    _ = B * e * e^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbe (sq_nonneg _)

structure Signs (X Y : ℝ) (σ c e : ℝ) : Prop where
  sep : ∃ B, 0 < B ∧ B*e ≤ 2 ∧ c * e ≤ σ * (Y+B*X)

lemma Signs.away (h : Signs X Y σ c e)
    (hs : |σ| = 1) (hx : |X| ≤ e^3) : c * e - 2*e^2 ≤ σ * Y :=
  let ⟨_, hb, hbe, hl⟩ := h.sep
  have ht := signed_small hb hbe hs hx
  by linarith only [hl, (abs_le.mp ht).2]

lemma Signs.sample (h : Signs X 0 1 c e) (he : 0 < e)
    (hc : 4*e ≤ c) : e^3 < X :=
  let ⟨B, hb, hbe, hl⟩ := h.sep
  have h1 : 2*e^3 < c*e*e := by
    nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg e), pow_pos he 3]
  have h2 : B*e*e^3 < B*e*X := by
    linarith only [mul_le_mul_of_nonneg_right hbe (pow_nonneg he.le 3), h1,
      mul_le_mul_of_nonneg_right hl he.le]
  lt_of_mul_lt_mul_left h2 (mul_pos hb he).le


lemma Signs.interior (g : Signs X Y σ c e) (d : Signs X (-Z) σ (1/2) e)
    (he : 0 < e) (he1 : e ≤ 1/16) (hc : 4*e ≤ c)
    (hs : |σ| = 1) (hx : |X| ≤ e^3) (hy : 0 < Y) : Z < -e/4 :=
  have h1 := g.away hs hx
  have h2 := d.away hs hx
  have h3 : 0 < σ * Y := by
    nlinarith only [h1, mul_le_mul_of_nonneg_right hc he.le, sq_pos_of_pos he]
  have h4 := pos_of_mul_pos_left h3 hy.le
  have h5 := (abs_of_pos h4).symm.trans hs
  by
    rw [h5, one_mul] at h2
    nlinarith only [h2, he, mul_le_mul_of_nonneg_right he1 he.le]

lemma actual_at_zero {t V : ℝ} (g : Signs X Y σ c e) (d : Signs X (-Z) σ (1/2) e)
    (he : 0 < e) (he1 : e ≤ 1/16) (hc : 4*e ≤ c)
    (hs : |σ| = 1) (hx : |X| ≤ e^3) (hy : 0 < Y)
    (ht : 1/8 ≤ t) (hv : |V-t*Z| ≤ e^3/100) : V < 0 :=
  have hz := g.interior d he he1 hc hs hx hy
  have ht0 : 0 < t := by linarith only [ht]
  have hsmall : e^3 ≤ e := pow_le_of_le_one he.le (by linarith) (by norm_num)
  by linarith only [mul_lt_mul_of_pos_left hz ht0,
    mul_le_mul_of_nonneg_right ht he.le, (abs_le.mp hv).2, hsmall, he]

end
end Prism

