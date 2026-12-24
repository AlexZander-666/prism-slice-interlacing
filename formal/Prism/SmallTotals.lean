import Prism.EdgeTotals
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

lemma Huge.quarter_room (h : Huge x) : 8*quarter x ≤ x :=
  have h1 : (8:ℝ) ≤ quarter x ^ 3 := le_trans (by linarith only [h.quarter_big])
    (le_self_pow₀ (show 1 ≤ quarter x by linarith only [h.quarter_big]) (by decide))
  by simpa only [←pow_succ,h.quarter_pow] using mul_le_mul_of_nonneg_right h1 h.quarter_pos.le

lemma edge_four (h : Large k n) (hx : Huge (aspect k n))
    (hs : abscissa inv k n j ≤ 2*quarter (aspect k n)) :
    4*edgeT inv k n j ≤ n := by
  have hf := Frame.aspect_of h
  have ht := mul_le_mul_of_nonneg_right
    (show 4*abscissa inv k n j ≤ aspect k n by linarith only [hs,hx.quarter_room]) hf.positive.le
  have he : 4*(edgeT inv k n j:ℝ) ≤ n := by rw [edgeT_eq h,hf.multiple];linarith only [ht]
  exact_mod_cast he

lemma small_log (h : Large k v.length) (g : Instance k v w)
    (ht : 4*edgeT inv k v.length j ≤ v.length) :
    |edgeL inv k v j - freeL inv k v.length j| ≤
      4*k*abscissa inv k v.length j^2/aspect k v.length := by
  have hf := Frame.aspect_of h
  have hn : 0 < v.length := by have := hf.large;omega
  have hq := adjusted_bounds inv g h.triple j
  have hp : 0 < (v.length.choose (edgeT inv k v.length j):ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hh := Real.log_le_log hp hq.alo
  have hl := Real.log_le_log (hp.trans_le hq.alo) hq.ahi
  have hb := free_cost hn ht
  have hc : 4*(edgeT inv k v.length j:ℝ)^2/v.length =
      4*k*abscissa inv k v.length j^2/aspect k v.length := by
    rw [edgeT_eq h, hf.multiple]
    have hk := hf.positive
    have hx := h.aspect_pos
    field_simp
  rw [←hc,edgeL,freeL,abs_sub_comm,edgeT,abs_of_nonneg (sub_nonneg.mpr hl)]
  exact le_trans (sub_le_sub_left hh _) hb

lemma small_ratio (h : Large k v.length) (g : Instance k v w)
    (ht : 4*edgeT inv k v.length j ≤ v.length) :
    |ratio inv k v w j - freeR inv (aspect k v.length) (abscissa inv k v.length j)| ≤
      4*(abscissa inv k v.length j/aspect k v.length)^2 := by
  rw [freeR,←edgeT_frac h,ratio,edgeWay h,edgeWay h]
  have hp := edge_count_pos inv g.level (by have := h.triple;omega) g.positive j
  rw [edgeWay h, Nat.cast_pos] at hp
  by_cases hz : edgeT inv k v.length j = 0
  · have hm : 2*flag inv ≤ edgeM inv k v.length j := by
      have ha := ceil_three h.level h.triple
      cases inv <;> simp [flag,edgeM]
      omega
    let u := (↑(edgeT inv k v.length j + flag inv * v.length : ℕ) : ℤ)
    have hb := bounded_fibre (m := edgeM inv k v.length j) (t := u) g (flag_le inv) hm 0
      (by omega) (by unfold u;omega)
    have hh := hb.mhi
    rw [Nat.cast_zero, zero_mul] at hh
    have hl := hb.mlo
    rw [Nat.cast_zero, zero_mul] at hl
    have hn : (v.length:ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < v.length by
      have := (Frame.aspect_of h).large;omega)).ne'
    have hi := sub_eq_zero.mp ((mul_eq_zero.mp (le_antisymm hh hl)).resolve_left hn)
    rw [hi, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hp).ne',hz]
    norm_num
  exact ways_rate g (flag_le inv) (edgeRoom h inv j (Nat.pos_of_ne_zero hz)) ht (by omega) hp

end
end Prism

