import Prism.Target
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Polynomial

/-! Assemble into one strictly ordered list the cells at the two ends and the
    phase cells in the middle. No assumption on prior root counts is used here. -/
namespace Prism

variable {P Q : ℝ[X]} {d k : ℕ} {p c : ℕ → ℝ} {v w : List ℕ}

/-- Alternating signs force a parent zero in every gap. -/
lemma bracket_zero (ha : StrictAntiOn c (Set.Iic d))
    (hs : ∀ j ≤ d, 0 < (-1 : ℝ)^j * P.eval (c j)) (j : ℕ) (hj : j < d) :
    ∃ t ∈ Set.Ioo (c (j+1)) (c j), P.eval t = 0 :=
  gap_zero (ha hj.le (Nat.succ_le_of_lt hj) (Nat.lt_succ_self _)) (hs _ hj) (hs _ hj.le)

/-- Build a single choice of one parent root per open gap. -/
lemma pick_roots (hz : c 0 = 0) (ha : StrictAntiOn c (Set.Iic d))
    (hs : ∀ j ≤ d, 0 < (-1 : ℝ)^j * P.eval (c j)) :
    ∃ p : ℕ → ℝ, p 0 = 0 ∧ ∀ j < d,
      p (j+1) ∈ Set.Ioo (c (j+1)) (c j) ∧ P.eval (p (j+1)) = 0 :=
  let w : ℕ → ℝ := fun j ↦
    if h : j < d then Classical.choose (bracket_zero ha hs j h) else 0
  ⟨Nat.rec (c 0) (fun j _ ↦ w j), hz, fun j hj ↦ by
    simpa only [Nat.rec, w, dif_pos hj] using
      Classical.choose_spec (bracket_zero ha hs j hj)⟩

/-- A root per gap suffices. Multiplicity and absence of additional roots
    follow downstream from the actual degree. -/
theorem signList_of_cells (hz : c 0 = 0) (ha : StrictAntiOn c (Set.Iic (deg k v)))
    (hs : ∀ j ≤ deg k v, 0 < (-1 : ℝ)^j * (numerator k v).eval (c j))
    (hgap : ∀ j < deg k v, ∀ t ∈ Set.Ioo (c (j+1)) (c j),
      (numerator k v).eval t = 0 → 0 < (-1 : ℝ)^(j+1) * (numerator k w).eval t) :
    SignList k v w :=
  let ⟨p, hp, hr⟩ := pick_roots hz ha hs
  have hnext : ∀ j < deg k v, p (j+1) < p j
    | 0, h => (hr 0 h).1.2.trans_eq (hz.trans hp.symm)
    | i+1, h => (hr _ h).1.2.trans (hr i (Nat.lt_of_succ_lt h)).1.1
  have test : ∀ j, 0 < j → j ≤ deg k v →
      (numerator k v).eval (p j) = 0 ∧ 0 < (-1 : ℝ)^j * (numerator k w).eval (p j)
    | 0, h, _ => (Nat.lt_irrefl _ h).elim
    | j+1, _, h => ⟨(hr j h).2, hgap j h _ (hr _ h).1 (hr _ h).2⟩
  ⟨p, hp, strictAntiOn_Iic_of_succ_lt hnext, test⟩

lemma phase_index {p : ℝ} {j : ℕ} (hlo : j*Real.pi < p)
    (hhi : p < (↑(j+1 : ℕ) : ℝ)*Real.pi) :
    (-1 : ℝ)^(j+1) * Real.sin p < 0 :=
  have hu : (↑(j+1 : ℕ) : ℝ)*Real.pi - p < Real.pi := by
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      sub_lt_iff_lt_add, add_comm Real.pi, add_lt_add_iff_right] using hlo
  neg_pos.mp ((Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hhi) hu).trans_eq
    (Real.sin_nat_mul_pi_sub p (j+1)))

lemma phase_evaluation {p F G a b M : ℝ} {j : ℕ} (hlo : j*Real.pi < p)
    (hhi : p < (↑(j+1 : ℕ) : ℝ)*Real.pi)
    (hb : 0 < b) (hM : 0 < M) (hc : |F / M - Real.cos p| < 4 / 5)
    (hs : |(G - a * F) / (b * M) + Real.sin p| < 1 / 4) (hz : F = 0) :
    0 < (-1 : ℝ)^(j+1) * G :=
  have hp := mul_pos_of_neg_of_neg (phase_index hlo hhi) (phase_at_root hb hM hc hs hz)
  pos_of_mul_pos_left (by simpa only [mul_mul_mul_comm ((-1 : ℝ)^(j+1)) (Real.sin p) G]
    using hp) (mul_self_nonneg (Real.sin p))

lemma cosine_near {p : ℝ} {j : ℕ} (h : |p-j*Real.pi| ≤ 1/2) :
    7/8 ≤ (-1:ℝ)^j * Real.cos p :=
  have hh := Real.one_sub_sq_div_two_le_cos (x := p-j*Real.pi)
  have ht := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  by
    rw [Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, mul_zero, add_zero] at hh
    linarith only [hh,ht]

/-- A small overlap at the seam cannot hide a parent root on the wrong side. -/
lemma phase_separated {p : ℝ} (hc : |Real.cos p| < 4/5) (j : ℕ) :
    1/2 < |p - j * Real.pi| :=
  lt_of_not_ge fun h ↦
    have hu := (cosine_near h).trans (le_abs_self _)
    by rw [abs_mul,abs_neg_one_pow, one_mul] at hu; linarith only [hc,hu]

/-- Exact polynomial evaluation from the two rational generating functions
    throughout a phase cell, with room for both seam errors. -/
theorem phase_gap {p a b M t : ℝ} {j : ℕ}
    (ht : t < 0) (hlo : j * Real.pi - 1/2 ≤ p)
    (hhi : p ≤ (↑(j+1 : ℕ) : ℝ)*Real.pi + 1/2)
    (hb : 0 < b) (hM : 0 < M)
    (hc : |(P.eval t / (1-t)^d) / M - Real.cos p| < 4/5)
    (hs : |(Q.eval t / (1-t)^(d+1) - a * (P.eval t / (1-t)^d)) / (b*M) +
      Real.sin p| < 1/4) (hz : P.eval t = 0) :
    0 < (-1 : ℝ)^(j+1) * Q.eval t :=
  have hF : P.eval t / (1-t)^d = 0 := by rw [hz, zero_div]
  have hcos : |Real.cos p| < 4/5 := by simpa only [hF, zero_div, zero_sub, abs_neg] using hc
  have hleft : j * Real.pi < p := by
    linarith [(lt_abs.mp (phase_separated hcos j)).resolve_right (by linarith)]
  have hright : p < (↑(j+1 : ℕ) : ℝ)*Real.pi := by
    linarith [(lt_abs.mp (phase_separated hcos (j+1))).resolve_left (by linarith)]
  have hp := phase_evaluation hleft hright hb hM hc hs hF
  have hden := pow_pos (sub_pos.mpr (ht.trans zero_lt_one)) (d+1)
  by simpa only [← mul_div_assoc, lt_div_iff₀ hden, zero_mul] using hp

/-- A sampled parent sign within half a radian of the ideal grid. -/
lemma phase_sample {p M t : ℝ} (d j : ℕ) (ht : t < 0)
    (hphase : |p - j * Real.pi| ≤ 1/2) (hM : 0 < M)
    (hc : |(P.eval t / (1-t)^d) / M - Real.cos p| < 4/5) :
    0 < (-1 : ℝ)^j * P.eval t :=
  have hden := mul_pos (pow_pos (sub_pos.mpr (ht.trans zero_lt_one)) d) hM
  have hh : |(-1:ℝ)^j * ((P.eval t / (1-t)^d) / M - Real.cos p)| < 4/5 := by
    rw [abs_mul,abs_neg_one_pow,one_mul]; exact hc
  by
    rw [div_div,mul_sub,← mul_div_assoc] at hh
    apply (div_pos_iff_of_pos_right hden).mp
    linarith only [(abs_lt.mp hh).1, cosine_near hphase]

end Prism
