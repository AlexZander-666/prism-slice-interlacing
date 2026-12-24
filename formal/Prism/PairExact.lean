import Prism.PairLog
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}
variable {J : ℕ}
variable {A B N u K X Y : ℝ}

lemma pair_exact (ha : 0 < A) (hn : 0 ≤ N) (hu : 0 ≤ u) (hs : 2*(u+1) ≤ A) :
    partSlope N (A-u) + partSlope N (A+1+u) - 2*log ((A+N)/A) =
      log (pairX (A+N) u) - log (pairY A u) := by
  have hb := add_pos_of_pos_of_nonneg ha hn
  have h1 : 0 < A-u := by linarith
  have h2 : 0 < A+N-1-u := by linarith
  have h3 : 0 < A+N+u := by positivity
  have h4 : 0 < A+1+u := by positivity
  rw [partSlope,partSlope,show A-u+N-1=A+N-1-u by ring,show A+1+u+N-1=A+N+u by ring,
    log_div h2.ne' h1.ne',log_div h3.ne' h4.ne',log_div hb.ne' ha.ne',pairX,pairY,
    log_div (mul_pos h2 h3).ne' (pow_pos hb 2).ne',log_div (mul_pos h1 h4).ne' (pow_pos ha 2).ne',
    log_mul h2.ne' h3.ne',log_mul h1.ne' h4.ne',log_pow,log_pow]
  push_cast
  ring

lemma pair_approx (ha : 0 < A) (hn : 0 ≤ N) (hu : 0 ≤ u) (hs : u+1 ≤ K)
    (hk : 2*K ≤ A) (hg : K^2*N/(A*(A+N)) ≤ 9) :
    |partSlope N (A-u) + partSlope N (A+1+u) - 2*log ((A+N)/A)| ≤ 40/A := by
  have hh : 2*(u+1) ≤ A := by linarith
  have hx := pairX_half (add_pos_of_pos_of_nonneg ha hn) hu (by linarith only [hn,hh])
  rw [pair_exact ha hn hu hh]
  exact (log_half_change hx (pairY_half ha hu hh)).trans
    ((mul_le_mul_of_nonneg_left (pair_close ha hn hu hs hg) (by norm_num)).trans_eq (by ring))

lemma freq_mass (h : Large k n) (inv : Bool) (hj : 0 < j) :
    let A := (edgeT inv k n j:ℝ)
    (k:ℝ)^2*n/(A*(A+n)) = freq inv k n j := by
  have hx := h.aspect_pos
  have hk := (Frame.aspect_of h).positive
  have ha := zero_lt_one.trans_le (abscissa_ge inv k n hj)
  dsimp only
  rw [edgeT_eq h,←h.recover,freq,curveRate]
  field_simp
  ring

lemma seam_mass (s : Seam inv k n J) :
    (10:ℝ)^6*k ≤ edgeT inv k n J := by
  rw [edgeT_eq s.large,mul_comm (10^6:ℝ)]
  exact mul_le_mul_of_nonneg_left s.abscissa_min (Nat.cast_nonneg _)


end
end Prism

