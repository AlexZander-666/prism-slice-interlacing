import Prism.Angle

open Finset Real

/-! The imaginary-part ratio decreases as the derivative ratio increases. -/
namespace Prism
noncomputable section

variable {k i : ℕ} {θ : ℝ}

def imagZ (k : ℕ) (θ : ℝ) (i : ℕ) :=
  sin (1/8*sin θ - i*θ) / shortW k i

lemma imagZ_eq (k : ℕ) (θ : ℝ) (i : ℕ) :
    imagZ k θ i = -(sin (i*θ - 1/8*sin θ) / shortW k i) := by
  rw [imagZ, ← neg_sub (i*θ), sin_neg, neg_div]

lemma Sector.imagZ_zero (g : Sector k θ) : 0 ≤ imagZ k θ 0 :=
  have ht := g.step.2.trans_le (half_le_self g.pos.le)
  have hπ := ht.trans_le (g.half.trans (half_le_self pi_pos.le))
  have hk : 0 < k := (by have := g.level; omega)
  by simpa only [imagZ, Nat.cast_zero, zero_mul, sub_zero] using
    div_nonneg (sin_nonneg_of_nonneg_of_le_pi g.step.1 hπ.le) (shortW_pos g.level hk).le

lemma Sector.imagZ_neg (g : Sector k θ) (hi : 0 < i) (hik : i < k) :
    imagZ k θ i ≤ -2*θ :=
  have hw : shortW k i ≤ 1/8 :=
    ((section_bounds g.level hik).2.trans (smallTerm_anti hi)).trans_eq (by simp [smallTerm])
  have hl := g.sin_lower hi hik
  by
    rw [imagZ_eq, neg_mul, neg_le_neg_iff, le_div_iff₀ (shortW_pos g.level hik)]
    linarith only [mul_le_mul_of_nonneg_left hw g.pos.le, hl]


lemma ratio_double {a b u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hb : 0 ≤ b)
    (hw : 10*v ≤ u) (hs : a ≤ 5*b) : 2 * (a/u) ≤ b/v := by
  rw [← mul_div_assoc, div_le_div_iff₀ hu hv]
  linarith only [mul_le_mul_of_nonneg_right hs hv.le, mul_le_mul_of_nonneg_left hw hb]

lemma Sector.imagZ_step (g : Sector k θ) (hi : 0 < i) (h : i+1 < k) :
    imagZ k θ (i+1) ≤ 2 * imagZ k θ i :=
  have hv := shortW_pos g.level h
  have hu := shortW_pos g.level (Nat.lt_of_succ_lt h)
  have hr := (le_div_iff₀ hv).mp (shortW_ratio g.level h).1
  have hl : (1:ℝ) ≤ i := by exact_mod_cast hi
  have h1 : 10*shortW k (i+1) ≤ shortW k i := by
    linarith only [hr, hv, mul_le_mul_of_nonneg_right hl hv.le]
  have h2 := ((by linarith only [g.pos] : 0 ≤ θ/4).trans (g.sin_lower (Nat.succ_pos _) h))
  by
    rw [imagZ_eq, imagZ_eq, mul_neg, neg_le_neg_iff]
    exact ratio_double hu hv h2 h1 (g.sin_shift h)

lemma Sector.imagZ_order (g : Sector k θ) :
    RatioOrder (imagZ k θ) k (θ/4) (tiny k) :=
  have hgap : ∀ i, i+1 < k → 2*(θ/4) ≤ imagZ k θ i - imagZ k θ (i+1)
    | 0, hi => by linarith only [g.imagZ_zero, g.imagZ_neg Nat.one_pos hi, g.pos]
    | i+1, hi => by
      linarith only [g.imagZ_step (Nat.succ_pos i) hi,
        g.imagZ_neg (Nat.succ_pos i) (Nat.lt_of_succ_lt hi), g.pos]
  ⟨hgap, fun i hi hik ↦ by linarith only [g.imagZ_neg hi hik, g.pos],
    fun _ hi ↦ quotient_floor g.level hi (neg_one_le_sin _),
    by linarith only [g.pos], by linarith only [g.half, pi_le_four]⟩

end
end Prism

