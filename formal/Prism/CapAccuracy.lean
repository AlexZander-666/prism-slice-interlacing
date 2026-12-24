import Prism.CapFunctions
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

lemma freeR_nn (inv : Bool) (hx : 0 < x) (ha : 0 ≤ a) : 0 ≤ freeR inv x a :=
  add_nonneg (Nat.cast_nonneg _) (div_nonneg ha hx.le)

lemma freeR_mul (inv : Bool) (hx : 0 < x) (a : ℝ) : x*freeR inv x a ≤ x+a := by
  rw [freeR,mul_add,mul_div_cancel₀ _ hx.ne']
  exact add_le_add_left (mul_le_of_le_one_right hx.le (by exact_mod_cast (Nat.sub_le 1 (flag inv)))) _

lemma high_log (h : Large k v.length) (g : Instance k v w) (hx : Huge (aspect k v.length))
    (hj : quarter (aspect k v.length) ≤ abscissa inv k v.length j) :
    |edgeL inv k v j - freeL inv k v.length j -
      correctionL inv k v (aspect k v.length) (aspect k v.length / abscissa inv k v.length j)| ≤
      2*eta (aspect k v.length) k := by
  have he := end_data h hx hj
  have hp := edge_count_pos inv g.level (by have := h.triple;omega) g.positive j
  have hi := uncapped_pos v.length (edgeT inv k v.length j)
  have ht := (he.trunc_parent g).log_norm (by linarith only [hx.eta_le k])
  rw [←actual_parent h g he.tp, he.log_pruned g, Complex.norm_real, Real.norm_eq_abs,
    exactAmp,abs_of_pos (div_pos hp hi),log_div hp.ne' hi.ne'] at ht
  exact ht

lemma high_ratio (h : Large k v.length) (g : Instance k v w) (hx : Huge (aspect k v.length))
    (hj : quarter (aspect k v.length) ≤ abscissa inv k v.length j) :
    |ratio inv k v w j - freeR inv (aspect k v.length) (abscissa inv k v.length j) *
      (1+correctionV inv k v w (aspect k v.length)
        (aspect k v.length / abscissa inv k v.length j))| ≤
      freeR inv (aspect k v.length) (abscissa inv k v.length j) * (8*eta (aspect k v.length) k) := by
  have he := end_data h hx hj
  have hv := freeR_nn inv hx.pos he.ap.le
  have ht := (he.trunc_child g).near_ratio (he.trunc_parent g)
    (by linarith only [hx.eta_le k]) (he.pruned_close g)
  have hu := (Complex.abs_re_le_norm _).trans ht
  rw [←actual_parent h g he.tp,←actual_child h g he.tp,←Complex.ofReal_div,Complex.sub_re,
    Complex.ofReal_re,pruned_V] at hu
  rw [actual_ratio h g he.tp,←mul_sub,abs_mul,abs_of_nonneg hv]
  exact mul_le_mul_of_nonneg_left hu hv


end
end Prism

