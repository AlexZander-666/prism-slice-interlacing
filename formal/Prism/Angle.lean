import Prism.DerivativeRatio

open Finset Real

/-! Elementary angle estimates for the residue sections. -/
namespace Prism

variable {k i : ℕ} {θ t : ℝ}

structure Sector (k : ℕ) (θ : ℝ) : Prop where
  level : 2 ≤ k
  pos : 0 < θ
  total : k*θ = π

lemma sector_level (hk : 2 ≤ k) : Sector k (π/k) :=
  have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  ⟨hk, div_pos pi_pos hp, mul_div_cancel₀ _ hp.ne'⟩

lemma Sector.half (g : Sector k θ) : θ ≤ π/2 :=
  have h : (2 : ℝ) ≤ k := by exact_mod_cast g.level
  by linarith only [mul_le_mul_of_nonneg_right h g.pos.le, g.total]

lemma Sector.cos (g : Sector k θ) : 0 ≤ Real.cos θ :=
  cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr (half_pos pi_pos).le).trans g.pos.le, g.half⟩

lemma Sector.sin (g : Sector k θ) : 0 < Real.sin θ :=
  sin_pos_of_pos_of_lt_pi g.pos (g.half.trans_lt (half_lt_self pi_pos))

lemma Sector.step (g : Sector k θ) : 0 ≤ 1/8 * Real.sin θ ∧ 1/8 * Real.sin θ < θ/2 :=
  ⟨mul_nonneg (by norm_num) g.sin.le, by linarith only [g.pos, sin_le g.pos.le]⟩

lemma Sector.margin (g : Sector k θ) : 4*tiny k ≤ θ/4 :=
  le_of_mul_le_mul_left (by linarith only [tiny_bound g.level, g.total, two_le_pi])
    (Nat.cast_pos.mpr (show 0 < k by have := g.level; omega) : 0 < (k : ℝ))


lemma sine_half (ht : 0 ≤ t) (hu : t ≤ π/2) : t/2 ≤ sin t :=
  have hh : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith only [pi_le_four])
  by linarith only [mul_le_mul_of_nonneg_right hh ht, mul_le_sin ht hu]

lemma Sector.chord (g : Sector k θ) (hl : θ/2 ≤ t) (hu : t ≤ π-θ/2) :
    θ/4 ≤ Real.sin t :=
  if ht : t ≤ π/2 then by
    linarith only [hl, sine_half ((half_pos g.pos).le.trans hl) ht]
  else
    have ha : θ/2 ≤ π-t := by linarith only [hu]
    have hb := sine_half ((half_pos g.pos).le.trans ha) (by linarith only [ht])
    by rw [sin_pi_sub] at hb; linarith only [ha, hb]

lemma Sector.sin_lower (g : Sector k θ) (hi : 0 < i) (hik : i < k) :
    θ/4 ≤ Real.sin (i*θ - 1/8*Real.sin θ) :=
  have hl : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hu : (i:ℝ)+1 ≤ k := by exact_mod_cast hik
  g.chord (by linarith only [g.step.2, mul_le_mul_of_nonneg_right hl g.pos.le])
    (by linarith only [g.step.1, mul_le_mul_of_nonneg_right hu g.pos.le, g.total, g.pos])


lemma Sector.sin_shift (g : Sector k θ) (hi : i+1 < k) :
    Real.sin (i*θ - 1/8*Real.sin θ) ≤
      5 * Real.sin ((↑(i+1 : ℕ):ℝ)*θ - 1/8*Real.sin θ) :=
  have he : i*θ - 1/8*Real.sin θ - ((↑(i+1 : ℕ):ℝ)*θ - 1/8*Real.sin θ) = -θ :=
    by push_cast; ring
  have hh := Real.abs_sin_sub_sin_le (i*θ - 1/8*Real.sin θ)
    ((↑(i+1 : ℕ):ℝ)*θ - 1/8*Real.sin θ)
  by
    rw [he, abs_neg, abs_of_pos g.pos] at hh
    linarith only [(abs_le.mp hh).2, g.sin_lower (Nat.succ_pos _) hi]

end Prism

