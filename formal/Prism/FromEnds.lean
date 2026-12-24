import Prism.Spans

open Polynomial Filter
/-! From the two marked series to signed parent roots on the physical axis. -/

namespace Prism

variable {k J j : ℕ} {v w : List ℕ} {T r : ℕ → ℝ} {a s : ℝ}

lemma Radii.nonneg {A : ℕ → ℝ} (hr : Radii A J r) (hj : j ≤ J) : 0 ≤ r j :=
  hr.zero.symm.trans_le (hr.strict.monotoneOn (Nat.zero_le J) hj (Nat.zero_le j))

lemma EdgeData.left_sample (e : EdgeData false k v w J r T)
    (h : Instance k v w) (hn : 2*k ≤ v.length) (hj : j ≤ J) :
    0 < (-1 : ℝ)^j * (numerator k v).eval (-r j) :=
  if hz : j = 0 then by simp only [hz, e.radii.zero, neg_zero, pow_zero, one_mul,
    (normalized h.level hn h.positive).constant, zero_lt_one]
  else sample_left h.level hn h.positive (e.radii.small hj)
    (e.radii.peak (edge_count_pos false h.level hn h.positive) (Nat.pos_of_ne_zero hz) hj)

lemma EdgeData.left_cell (e : EdgeData false k v w J r T)
    (h : Instance k v w) (hn : 2*k ≤ v.length) (hj : j < J) :
    Cell k v w j (-r j) (-r (j+1)) :=
  cell_of_signs (neg_lt_neg (e.radii.next hj)) (e.left_sample h hn hj.le)
    (e.left_sample h hn hj) fun t ht hz ↦
      have hl : r j < -t := lt_neg.mpr ht.2
      have hu : -t < r (j+1) := neg_lt.mp ht.1
      have hg := edge_gap_of_tilt h hn e.radii e.tilted hj
      by simpa only [neg_neg] using (marked_left_sign h hn
        ((e.radii.nonneg hj.le).trans_lt hl) (hu.trans (e.radii.small hj))
        hl.le hu.le hg (by simpa only [neg_neg] using hz))

theorem EdgeData.left_span (e : EdgeData false k v w J r T)
    (h : Instance k v w) (hn : 2*k ≤ v.length) : Span k v w 0 J 0 (-r J) :=
  ⟨fun j ↦ -r j, by simp only [e.radii.zero, neg_zero], rfl, fun _ _ hj ↦ e.left_cell h hn hj⟩


noncomputable def farCut (a : ℝ) (r : ℕ → ℝ) (j : ℕ) :=
  if j = 0 then a else (-r j)⁻¹

lemma farCut_next (a : ℝ) (r : ℕ → ℝ) (j : ℕ) : farCut a r (j+1) = (-r (j+1))⁻¹ :=
  if_neg (Nat.succ_ne_zero j)

lemma Radii.pos {A : ℕ → ℝ} (hr : Radii A J r)
    (h0 : 0 < j) (hj : j ≤ J) : 0 < r j :=
  hr.zero.symm.trans_lt (hr.strict (Nat.zero_le J) hj h0)

lemma farCut_lt {A : ℕ → ℝ} (hr : Radii A J r)
    (ha : a < (-r 1)⁻¹) (hj : j < J) :
    farCut a r j < farCut a r (j+1) :=
  if h0 : j = 0 then by simpa only [h0, farCut, if_true, if_neg (Nat.succ_ne_zero _)] using ha
  else by simpa only [farCut, if_neg h0, if_neg (Nat.succ_ne_zero _), inv_neg] using
    neg_lt_neg (inv_strictAnti₀ (hr.pos (Nat.pos_of_ne_zero h0) hj.le) (hr.next hj))

lemma farCut_gap {A : ℕ → ℝ} {t : ℝ} (hr : Radii A J r) (hj : j < J)
    (ht : t ∈ Set.Ioo (farCut a r j) (farCut a r (j+1))) :
    ∃ s : ℝ, 0 < s ∧ r j < s ∧ s < r (j+1) ∧ t = (-s)⁻¹ :=
  have hu : (r (j+1))⁻¹ < -t := by
    simpa only [farCut_next, inv_neg, lt_neg] using ht.2
  have hnt := (inv_pos.mpr (hr.positive _ hj)).trans hu
  have hl : r j < (-t)⁻¹ :=
    if h0 : j = 0 then by simpa only [h0, hr.zero] using inv_pos.mpr hnt
    else (lt_inv_comm₀ (hr.pos (Nat.pos_of_ne_zero h0) hj.le) hnt).mpr
      (by simpa only [farCut, if_neg h0, inv_neg, neg_lt] using ht.1)
  ⟨(-t)⁻¹, inv_pos.mpr hnt, hl, (inv_lt_comm₀ hnt (hr.positive j hj)).mpr hu,
    by simp only [inv_neg, neg_neg, inv_inv]⟩


lemma EdgeData.right_sample (e : EdgeData true k v w J r T)
    (h : Instance k v w) (hn : 2*k ≤ v.length) (hd : J ≤ deg k v)
    (ha : 0 < (-1 : ℝ)^(deg k v) * (numerator k v).eval a) (hj : j ≤ J) :
    0 < (-1 : ℝ)^(deg k v-j) * (numerator k v).eval (farCut a r j) :=
  if h0 : j = 0 then by simpa only [h0, farCut, if_true, Nat.sub_zero] using ha
  else
    have hp := e.radii.peak (edge_count_pos true h.level hn h.positive) (Nat.pos_of_ne_zero h0) hj
    by simpa only [farCut, if_neg h0] using
      sample_right h.level hn h.positive (e.radii.small hj) hp (hj.trans hd)

lemma EdgeData.right_cell (e : EdgeData true k v w J r T)
    (h : Instance k v w) (hn : 2*k ≤ v.length) (hd : J ≤ deg k v)
    (ha : 0 < (-1 : ℝ)^(deg k v) * (numerator k v).eval a)
    (hfar : a < (-r 1)⁻¹) (hj : j < J) :
    Cell k v w (deg k v-(j+1)) (farCut a r (j+1)) (farCut a r j) :=
  have he : deg k v-(j+1)+1 = deg k v-j := by omega
  cell_of_signs (farCut_lt e.radii hfar hj) (e.right_sample h hn hd ha hj)
    (he.symm ▸ e.right_sample h hn hd ha hj.le) fun t ht hz ↦
      let ⟨s, hs, hl, hu, heq⟩ := farCut_gap e.radii hj ht
      have hg := edge_gap_of_tilt h hn e.radii e.tilted hj
      have hc := marked_right_sign h hn hs (hu.trans (e.radii.small hj))
        hl.le hu.le hg (hj.trans_le hd) (heq ▸ hz)
      by simpa only [he, heq] using hc


theorem EdgeData.right_span (e : EdgeData true k v w J r T) (h : Instance k v w)
    (hn : 2*k ≤ v.length) (hd : J ≤ deg k v) (hJ : 0 < J) :
    ∃ a, Span k v w (deg k v-J) (deg k v) (-r J)⁻¹ a :=
  have hp := normalized h.level hn h.positive
  let ⟨a, hs, hfar⟩ := ((far_sign hp.leading).and (eventually_lt_atBot ((-r 1)⁻¹))).exists
  have ha : 0 < (-1 : ℝ)^(deg k v) * (numerator k v).eval a :=
    (show (numerator k v).natDegree = deg k v from hp.degree) ▸ hs
  let c := fun i ↦ farCut a r (deg k v-i)
  have hl : c (deg k v-J) = (-r J)⁻¹ := by
    simp only [c, Nat.sub_sub_self hd, farCut, if_neg hJ.ne']
  have hu : c (deg k v) = a := by simp only [c, Nat.sub_self, farCut, if_true]
  ⟨a, c, hl, hu, fun i hi hi' ↦
    have hj : deg k v-(i+1) < J := by omega
    by simpa only [c, show deg k v-(i+1)+1 = deg k v-i by omega, Nat.sub_sub_self hi'.le]
      using e.right_cell h hn hd ha hfar hj⟩

end Prism

