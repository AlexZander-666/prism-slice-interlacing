import Prism.EdgeValue

open Polynomial Finset

/-! Endpoint tests on the actual integer input, with no free row parameters. -/
namespace Prism
noncomputable section

variable {k m n j : ℕ} {v w c : List ℕ} {r s b x : ℝ}

lemma fill_closed (m : ℕ) : ∀ (c : List ℕ) (k : ℕ),
    (∀ d ∈ c, 0 < d) → k ≤ c.length →
    ∃ ys, List.Forall₂ (fun y d ↦ y ≤ m*d) ys c ∧ ys.sum = m*k
  | [], 0, _, _ => ⟨[], .nil, (Nat.mul_zero m).symm⟩
  | [], _+1, _, h => (Nat.not_succ_le_zero _ h).elim
  | d :: c, 0, hc, _ =>
    let ⟨ys, hy, hs⟩ := fill_closed m c 0
      (fun _ h ↦ hc _ (List.mem_cons_of_mem _ h)) (Nat.zero_le _)
    ⟨0 :: ys, .cons (Nat.zero_le _) hy, by rw [List.sum_cons, zero_add, hs]⟩
  | d :: c, k+1, hc, h =>
    let ⟨ys, hy, hs⟩ := fill_closed m c k
      (fun _ hh ↦ hc _ (List.mem_cons_of_mem _ hh)) (Nat.le_of_succ_le_succ h)
    ⟨m :: ys, .cons (Nat.le_mul_of_pos_right m (hc d List.mem_cons_self)) hy,
      by rw [List.sum_cons, hs, Nat.mul_succ, Nat.add_comm]⟩

lemma has_closed (hn : k ≤ c.length) (hc : ∀ d ∈ c, 0 < d) (m : ℕ) :
    0 < count 0 m k c :=
  let ⟨ys, hx, hs⟩ := fill_closed m c k hc hn
  card_pos.mpr ⟨ys, (closed_points ys).mpr ⟨hx, hs⟩⟩

/-- The zero-side and reciprocal-side coefficients. The offset uses the parent
    length n for both rows, even when the child codegree increases. -/
def edgeCount (inv : Bool) (k n : ℕ) (c : List ℕ) (i : ℕ) : ℝ :=
  if inv then openSeq k c (↑(i + n ⌈/⌉ k : ℕ) : ℤ) else closedSeq k c i

def edgeExponent (inv : Bool) (k n : ℕ) (c : List ℕ) : ℕ :=
  if inv then c.length - n ⌈/⌉ k else 0

def edgePoint (inv : Bool) (s : ℝ) : ℝ := if inv then (-s)⁻¹ else -s

def ratio (inv : Bool) (k : ℕ) (v w : List ℕ) (i : ℕ) : ℝ :=
  edgeCount inv k v.length w i / edgeCount inv k v.length v i

lemma edge_value (inv : Bool) (hk : 2 ≤ k) (hn : 2*k ≤ c.length)
    (hc : ∀ d ∈ c, 0 < d) (hp : 0 < s) (hs : s < 1) (hle : n ≤ c.length) :
    EdgeValue (edgeCount inv k n c) s ((numerator k c).eval (edgePoint inv s))
      (edgeExponent inv k n c) :=
  match inv with
  | false => closed_value hk hn hc hp hs
  | true => open_value hk hn hc hp hs ((gc_mul_ceilDiv (by omega : 0 < k)).monotone_l hle)

lemma edge_count_pos (inv : Bool) (hk : 2 ≤ k) (hn : 2*k ≤ c.length)
    (hc : ∀ d ∈ c, 0 < d) (i : ℕ) : 0 < edgeCount inv k c.length c i :=
  match inv with
  | false => by
    simpa [edgeCount, closedSeq] using has_closed (k := k) (by omega) hc i
  | true =>
    let a := c.length ⌈/⌉ k
    have ⟨h2, _, hle⟩ := codegree_bounds hk hn
    have hstep : a ≤ i+a := Nat.le_add_left _ _
    have hm : 2 ≤ i+a := h2.trans hstep
    have ht := hle.trans (Nat.mul_le_mul_right k hstep)
    show 0 < openSeq k c (↑(i+a) : ℤ) from by
      simpa only [openSeq, if_pos (show 0 < i+a by omega),
        Int.toNat_natCast, Nat.cast_pos] using has_interior hn hc hm ht

lemma edge_ratio (inv : Bool) (h : Instance k v w) (hn : 2*k ≤ v.length) (i : ℕ) :
    edgeCount inv k v.length w i = edgeCount inv k v.length v i * ratio inv k v w i :=
  (mul_div_cancel₀ _ (edge_count_pos inv h.level hn h.positive i).ne').symm

/-- Reduced hypotheses on the mother coefficients and the exact ratio of
    counts, as in E11 and E15. -/
structure EdgeGap (inv : Bool) (k : ℕ) (v w : List ℕ) (j : ℕ) (r b : ℝ) : Prop where
  inner : 0 < j → Peak (edgeCount inv k v.length v) r j
  outer : Peak (edgeCount inv k v.length v) b (j+1)
  diff : 9/10 ≤ (v.length : ℝ)/k * (ratio inv k v w (j+1) - ratio inv k v w j)
  lip : ∀ i : ℕ, (v.length : ℝ)/k * |ratio inv k v w i - ratio inv k v w j| ≤
    2 * |(i : ℝ) - j|

theorem marked_edge_sign {inv : Bool} (h : Instance k v w) (hn : 2*k ≤ v.length)
    (hp : 0 < s) (hs : s < 1) (hrs : r ≤ s) (hsb : s ≤ b) (hg : EdgeGap inv k v w j r b)
    (hz : (numerator k v).eval (edgePoint inv s) = 0) :
    0 < (-1 : ℝ)^(j+1+edgeExponent inv k v.length w) *
      (numerator k w).eval (edgePoint inv s) :=
  have hw := (Nat.le_succ _).trans_eq h.length.symm
  have hk := h.level
  have hx : 0 < (v.length : ℝ) / k :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  edge_comparison (edge_value inv hk hn h.positive hp hs le_rfl)
    (edge_value inv hk (hn.trans hw) h.child_positive hp hs hw) (edge_ratio inv h hn)
    (gap_of_peaks (edge_count_pos inv hk hn h.positive) hg.inner hg.outer hp hrs hsb
      hx hg.diff hg.lip) hz

lemma parity_shift {D i l : ℕ} (h : D = i + 2*l) :
    (-1 : ℝ)^D = (-1 : ℝ)^i := by
  rw [h, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- A root counted j+1 from the reciprocal end has global index D-j. -/
theorem marked_right_sign (h : Instance k v w) (hn : 2*k ≤ v.length)
    (hp : 0 < s) (hs : s < 1) (hrs : r ≤ s) (hsb : s ≤ b)
    (hg : EdgeGap true k v w j r b) (hj : j < deg k v)
    (hz : (numerator k v).eval (-s)⁻¹ = 0) :
    0 < (-1 : ℝ)^(deg k v-j) * (numerator k w).eval (-s)⁻¹ :=
  have ha := (codegree_bounds h.level hn).2.1
  have hd : j+1+edgeExponent true k v.length w = deg k v - j + 2*(j+1) := by
    simp only [edgeExponent, if_true, h.length, deg] at *
    omega
  by simpa only [parity_shift hd, edgePoint, if_true] using
    marked_edge_sign h hn hp hs hrs hsb hg hz

theorem marked_left_sign (h : Instance k v w) (hn : 2*k ≤ v.length)
    (hp : 0 < s) (hs : s < 1) (hrs : r ≤ s) (hsb : s ≤ b)
    (hg : EdgeGap false k v w j r b)
    (hz : (numerator k v).eval (-s) = 0) :
    0 < (-1 : ℝ)^(j+1) * (numerator k w).eval (-s) :=
  marked_edge_sign h hn hp hs hrs hsb hg hz

end
end Prism
