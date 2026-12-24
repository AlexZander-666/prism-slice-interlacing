import Prism.Binomial

open Finset

/-! The comparison to the factorial coefficients simultaneously for mother and mark. -/
namespace Prism
noncomputable section

variable {n T k r : ℕ} {q y A M a L U c b : ℝ}

lemma common_bound (ha : c*L ≤ A) (hb : A ≤ c*U)
    (hl : L ≤ b) (hu : b ≤ U) (hc : 0 ≤ c) (ht : c ≤ 2^T) :
    |A-c*b| ≤ 2^T*(U-L) :=
  have hm := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (hl.trans hu))
  abs_le.mpr ⟨by linarith only [ha, hm, mul_le_mul_of_nonneg_left hu hc],
    by linarith only [hb, hm, mul_le_mul_of_nonneg_left hl hc]⟩

lemma scaled_error (hn : 0 < n) (hy : 0 ≤ y)
    (ha : c*n.choose T ≤ A) (hb : A ≤ c*uncapped n T) (hc : 0 ≤ c) (ht : c ≤ 2^T) :
    |A * (y/n)^T - c*(y^T/T.factorial)| ≤ deficit n (2*(y/n)) T :=
  have he := common_bound ha hb (Nat.choose_le_pow_div T n) (uncapped_upper hn T) hc ht
  have hs := mul_le_mul_of_nonneg_right he (pow_nonneg (div_nonneg hy (Nat.cast_nonneg n)) T)
  by
    rw [← scaled_choose n T hn, ← mul_assoc, ← sub_mul, abs_mul,
      abs_of_nonneg (pow_nonneg (div_nonneg hy (Nat.cast_nonneg n)) T),
      deficit, mul_pow, ← mul_assoc, mul_comm _ ((2:ℝ)^T)]
    exact hs


lemma CoeffBounds.mother (h : CoeffBounds n T A M) (hn : 0 < n) (hy : 0 ≤ y) :
    |A * (y/n)^T - y^T/T.factorial| ≤ deficit n (2*(y/n)) T := by
  simpa only [one_mul] using scaled_error hn hy
    (c := 1) ((one_mul _).trans_le h.alo) (h.ahi.trans_eq (one_mul _).symm)
    zero_le_one (one_le_pow₀ (by norm_num))

lemma CoeffBounds.mark (h : CoeffBounds n T A M) (hn : 0 < n) (hy : 0 ≤ y) :
    |M * (y/n)^T - T*(y^T/T.factorial)| ≤ deficit n (2*(y/n)) T :=
  scaled_error hn hy h.mlo h.mhi (Nat.cast_nonneg T)
    (by exact_mod_cast (Nat.lt_two_pow_self (n := T)).le)

def edgeTerms (k r : ℕ) (A : ℕ → ℝ) (q : ℝ) (j : ℕ) :=
  (-1:ℝ)^j * (A j * q^(k*j+r))

def cycTerm (k r : ℕ) (y : ℝ) (j : ℕ) :=
  (-1:ℝ)^j * (y^(k*j+r) / (k*j+r).factorial)


lemma Fit.series_bound {Y F G : ℝ} {f g : ℕ → ℝ} (h : Fit n k Y)
    (hk : 0 < k) (hy : 0 ≤ y) (hu : y ≤ Y)
    (hf : HasSum f F) (hg : HasSum g G)
    (hfg : ∀ j, |f j - g j| ≤ deficit n (2*(y/n)) (k*j+r)) :
    |F-G| ≤ tiny k^3/100 :=
  have hp : 0 ≤ 2*(y/n) := by positivity
  have he := hasSum_deficit h.length hp ((h.half hu).trans_lt (by norm_num))
  have hs := (hf.sub hg).summable.norm
  have hi : Function.Injective (fun j : ℕ ↦ k*j+r) := fun _ _ hh ↦
    Nat.eq_of_mul_eq_mul_left hk (Nat.add_right_cancel hh)
  have ht : ∀ j, ‖f j - g j‖ ≤ deficit n (2*(y/n)) (k*j+r) := by
    simpa only [Real.norm_eq_abs] using hfg
  have h1 := hs.tsum_le_tsum_of_inj _ hi (fun _ _ ↦ deficit_nonneg h.length hp _) ht he.summable
  have h2 := (norm_tsum_le_tsum_norm hs).trans (h1.trans_eq he.tsum_eq)
  by simpa only [(hf.sub hg).tsum_eq, Real.norm_eq_abs] using h2.trans (h.small hy hu)

end
end Prism

