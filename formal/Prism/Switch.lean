import Prism.Central

open Finset

/-! Signed weighted averages with a single sign change. -/
namespace Prism

variable {a w z d : ℕ → ℝ} {k q l : ℕ} {σ e c b : ℝ}

/-- One change of sign, permitting zeros and permitting q = k. -/
structure Switch (a : ℕ → ℝ) (k q : ℕ) (σ : ℝ) : Prop where
  sign : |σ| = 1
  start : 0 < q
  stop : q ≤ k
  left : ∀ l < q, 0 ≤ σ * a l
  right : ∀ l < k, q ≤ l → σ * a l ≤ 0

structure Straddle (z : ℕ → ℝ) (k q : ℕ) (b c : ℝ) : Prop where
  left : ∀ l < q, c ≤ z l - b
  right : ∀ l < k, q ≤ l → z l - b ≤ -c

lemma Switch.summand (h : Switch a k q σ) (g : Straddle z k q b c)
    (hl : l < k) :
    c * |a l| ≤ (z l - b) * (σ * a l) :=
  have he : |σ * a l| = |a l| := by rw [abs_mul, h.sign, one_mul]
  if hq : l < q then
    have hn := h.left l hq
    (congrArg (c * ·) ((abs_of_nonneg hn).symm.trans he).symm).trans_le
      (mul_le_mul_of_nonneg_right (g.left l hq) hn)
  else
    have hn := h.right l hl (le_of_not_gt hq)
    have hh := mul_le_mul_of_nonpos_right (g.right l hl (le_of_not_gt hq)) hn
    by simpa only [← he, abs_of_nonpos hn, mul_neg, neg_mul] using hh


lemma Switch.weighted (h : Switch a k q σ) (g : Straddle z k q b c)
    (hc : 0 ≤ c) (hw : ∀ l < k, e ≤ w l) (he : 0 ≤ e)
    (hm : 1 ≤ ∑ i ∈ range k, |a i|) :
    c * e ≤ σ * ((∑ i ∈ range k, z i * w i * a i) - b * ∑ i ∈ range k, w i * a i) :=
  have hb : c*e ≤ c*e * ∑ i ∈ range k, |a i| :=
    le_mul_of_one_le_right (mul_nonneg hc he) hm
  have h0 : ∀ i < k, c*e*|a i| ≤ σ * (z i * w i * a i - b * (w i * a i)) :=
    fun i hi ↦
      calc
        _ ≤ c * w i * |a i| := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hw i hi) hc) (abs_nonneg _)
        _ = w i * (c * |a i|) := by ring
        _ ≤ w i * ((z i-b) * (σ * a i)) :=
          mul_le_mul_of_nonneg_left (h.summand g hi) (he.trans (hw i hi))
        _ = _ := by ring
  by
    rw [mul_sum] at hb
    simpa only [← mul_sum, sum_sub_distrib] using
      hb.trans (sum_le_sum fun i hi ↦ h0 i (mem_range.mp hi))


lemma straddle_cut (hq : 0 < q) (hk : q ≤ k)
    (hd : ∀ i, i+1 < k → 2*c ≤ z i - z (i+1)) (hc : 0 < c)
    (hl : b+c ≤ z (q-1)) (hr : q < k → z q ≤ b-c) :
    Straddle z k q b c :=
  have ha : StrictAntiOn z (Set.Iic (k-1)) :=
    strictAntiOn_Iic_of_succ_lt fun i hi ↦
      sub_pos.mp ((by positivity : 0 < 2*c).trans_le (hd i (by omega)))
  have h1 : ∀ l < q, b+c ≤ z l := fun l hh ↦
    hl.trans (ha.antitoneOn (by show l ≤ k-1; omega) (by show q-1 ≤ k-1; omega)
      (by show l ≤ q-1; omega))
  have h2 : ∀ l < k, q ≤ l → z l ≤ b-c := fun l hh hh' ↦
    (ha.antitoneOn (by show q ≤ k-1; omega) (by show l ≤ k-1; omega)
      hh').trans (hr (hh'.trans_lt hh))
  ⟨fun l hh ↦ by linarith only [h1 l hh],
    fun l hh hh' ↦ by linarith only [h2 l hh hh']⟩


/-- A threshold may be taken negative when all ratios from index one on
    are negative. This also covers the last sign block. -/
lemma negative_cut (hq : 0 < q) (hk : q ≤ k) (hk2 : 2 ≤ k)
    (hd : ∀ i, i+1 < k → 2*c ≤ z i - z (i+1)) (hc : 0 < c)
    (hn : ∀ i, 0 < i → i < k → z i ≤ -2*c)
    (hb : ∀ i < k, -b ≤ z i) :
    ∃ B, -(b+c) ≤ B ∧ B < 0 ∧ Straddle z k q B c :=
  if hl : q < k then
    have hprev := hd (q-1) (by omega)
    have h1 : z q+c+c ≤ z (q-1) := by
      rw [Nat.sub_add_cancel hq] at hprev
      linarith only [hprev]
    ⟨z q+c, by linarith only [hc, hb q hl], by linarith only [hc, hn q hq hl],
      straddle_cut hq hk hd hc h1 (fun _ ↦ le_of_eq (add_sub_cancel_right _ _).symm)⟩
  else
    have h1 : z (q-1) - c + c ≤ z (q-1) := (sub_add_cancel _ _).le
    have h2 := hn (q-1) (by omega) (by omega)
    ⟨z (q-1)-c, by linarith only [hb (q-1) (by omega)], by linarith only [hc, h2],
      straddle_cut hq hk hd hc h1 (fun h' ↦ (hl h').elim)⟩

end Prism

