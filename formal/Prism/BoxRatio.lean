import Prism.BoxCompare
open Finset
namespace Prism
noncomputable section
variable {e m n k d l T : ℕ} {v w c : List ℕ} {t : ℤ} {B : ℤ → ℝ}

lemma box_rate {N A U t : ℝ} (ha : 0 < A) (hn : 0 < N) (hd : 4*t ≤ N)
    (hl : t*(N-3*t)*A ≤ N^2*U) (hu : (N-2*t)*U ≤ t*A) :
    |U/A - t/N| ≤ 4*(t/N)^2 := by
  have hf : 0 < N - 2*t := by linarith
  apply abs_sub_le_iff.mpr
  constructor
  · field_simp
    apply (mul_le_mul_iff_right₀ hf).mp
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg N),
      mul_nonneg (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hd)) ha.le]
  · field_simp
    linarith only [hl, mul_nonneg (sq_nonneg t) ha.le]

theorem floorExtra_rate (hn : n = c.length+1) (hc : ∀ a ∈ c, 0 < a)
    (hd : 0 < d) (he : e ≤ 1) (hm : e+1+e ≤ m) (hT : 4*T ≤ n)
    (ha : 0 < floorCount e m ((d+1)::c) T) :
    |floorExtra e m d c T / floorCount e m ((d+1)::c) T - (T:ℝ)/n| ≤ 4*((T:ℝ)/n)^2 := by
  have hs : BoxSlope n (floorCount e m ((d+1)::c)) := by
    rw [show n = ((d+1)::c).length from hn]
    exact floorCount_slope (room_all hm (by simp; exact hc))
  have h0 : floorExtra e m d c 0 = 0 := by
    have h := marked_upper (t := 0+↑(e*(c.length+1) : ℕ)) he m d c hn 0 (by rw [hn]; omega)
    rw [Nat.zero_mul] at h
    have hz := (Nat.eq_zero_of_le_zero h)
    rw [floorExtra, (Nat.mul_eq_zero.mp hz).resolve_left (by omega), Nat.cast_zero]
  have hu := box_step_upper hs (floorCount_nn _ _ _) (floorExtra_nn _ _ d c) h0
    (floorExtra_le (le_trans (by omega : 2*e ≤ m) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) c) hT
  have hl := box_step_lower hs (floorCount_nn _ _ _) (floorExtra_ge hd hm c) hT
  exact box_rate ha (by exact_mod_cast (by omega : 0 < n))
    (by exact_mod_cast hT) hl hu

theorem ways_rate (h : Instance k v w) (he : e ≤ 1) (hm : e+1+e ≤ m) (hT : 4*T ≤ v.length)
    (ht : t-↑(e*v.length:ℕ) = T) (ha : 0 < ways e m v t) :
    |(ways e m w t:ℝ) / ways e m v t - (↑(1-e:ℕ)+(T:ℝ)/v.length)| ≤ 4*((T:ℝ)/v.length)^2 := by
  obtain ⟨d,c,hd,hv,hw⟩ := h.mark
  have hc : ∀ a ∈ c, 0 < a :=
    fun a ha ↦ h.positive a (hv.mem_iff.mpr (List.mem_cons_of_mem _ ha))
  have hn : v.length = c.length+1 := hv.length_eq
  have hh : (T:ℤ)+↑(e*(c.length+1):ℕ) = t := by rw [← hn]; omega
  rw [ways_perm e m hv] at ha
  have hu := floorExtra_rate hn hc hd he hm hT (by
    rw [floorCount, List.length_cons, hh]
    exact_mod_cast ha)
  rw [floorCount, List.length_cons, floorExtra, hh] at hu
  have hp : (ways e m ((d+1)::c) t:ℝ) ≠ 0 := by positivity
  rw [ways_perm e m hv, ways_perm e m hw, extra_id he hd, Nat.cast_add, Nat.cast_mul,
    add_div, mul_div_cancel_right₀ _ hp, add_sub_add_left_eq_sub]
  exact hu

end
end Prism

