import Prism.Moment

open Polynomial

/-! The actual values compared to the residue sections and their first moments. -/
namespace Prism
noncomputable section

variable {k r n i : ℕ} {v w : List ℕ} {A : ℕ → ℝ}
variable {Y q y X F G : ℝ}

lemma EdgeValue.normalization (h : EdgeValue A (q^k) F i) (hq : 0 < q) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ HasSum (edgeTerms k r A q) (C*((-1:ℝ)^i * F)) :=
  let ⟨M,hM,hval⟩ := h.scale
  have hs := h.converges.hasSum.mul_left (q^r)
  have he : (fun j ↦ q^r * (A j * (-(q^k))^j)) = edgeTerms k r A q :=
    funext fun j ↦ by
      rw [edgeTerms, pow_add, pow_mul q k j, neg_eq_neg_one_mul (q^k), mul_pow]
      ring
  have hc : (q^r/M)*((-1:ℝ)^i * F) = q^r * ∑' j, A j * (-(q^k))^j := by
    rw [← hval, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hM.ne']
  ⟨q^r/M, div_pos (pow_pos hq _) hM, by rw [hc, ← he]; exact hs⟩

lemma mark_series (inv : Bool)
    (ha : HasSum (edgeTerms k r (edgeCount inv k v.length v) q) F)
    (hb : HasSum (edgeTerms k r (edgeCount inv k v.length w) q) G) :
    HasSum (edgeTerms k r (markedSeq inv k v w) q)
      (v.length * (G - if inv then 0 else F)) :=
  match inv with
  | false => by
    unfold edgeTerms at *
    simpa only [markedSeq, Bool.false_eq_true, if_false, sub_mul, mul_sub, mul_assoc,
      mul_left_comm (v.length : ℝ)] using (hb.sub ha).mul_left (v.length : ℝ)
  | true => by
    unfold edgeTerms at *
    simpa only [markedSeq, if_true, sub_zero, mul_assoc, mul_left_comm (v.length : ℝ)]
      using hb.mul_left (v.length : ℝ)


def fixedPoint (inv : Bool) (k n : ℕ) (y : ℝ) := edgePoint inv ((y/n)^k)

def fixedEval (inv : Bool) (k n : ℕ) (c : List ℕ) (y : ℝ) :=
  (-1:ℝ)^(edgeExponent inv k n c) * (numerator k c).eval (fixedPoint inv k n y)

lemma Fit.radius_lt (fit : Fit n k Y) (hy : 0 < y) (hu : y ≤ Y) :
    0 < y/n ∧ y/n < 1 :=
  have hn := (Nat.cast_pos (α := ℝ)).mpr fit.length
  ⟨div_pos hy hn, by linarith only [fit.half hu]⟩

theorem fixed_approx (inv : Bool) (h : Instance k v w) (hn : 3*k ≤ v.length)
    (fit : Fit v.length k Y) (hy : 0 < y) (hu : y ≤ Y) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      CloseSection k (residue inv k v.length) y
        (C * fixedEval inv k v.length v y)
        (v.length * (D * fixedEval inv k v.length w y -
          if inv then 0 else C * fixedEval inv k v.length v y)) :=
  have hk : 2 ≤ k := h.level
  have hl : 2*k ≤ v.length := by omega
  have hw := (Nat.le_succ _).trans_eq h.length.symm
  have ⟨hq,hq'⟩ := fit.radius_lt hy hu
  have hp := pow_pos hq k
  have hs := pow_lt_one₀ hq.le hq' (show k ≠ 0 by omega)
  let r := residue inv k v.length
  let ⟨C,hC,hF⟩ := (edge_value inv hk hl h.positive hp hs le_rfl).normalization hq r
  let ⟨D,hD,hG⟩ := (edge_value inv hk (hl.trans hw) h.child_positive hp hs hw).normalization hq r
  ⟨C,D,hC,hD,fit.approx (residue_lt inv hk hn) hy.le hu (adjusted_bounds inv h hn)
    hF (mark_series inv hF hG)⟩

end
end Prism

