import Prism.ScaleRate
open Real
/-! Common numerical scale for the large-ratio estimates. -/
namespace Prism
noncomputable section
variable {x y R T : ℝ} {k n m i j : ℕ} {v w : List ℕ}

lemma Huge.inv_power (h : Huge x) {a : ℝ} (ha : a ≤ x) (hi : i < j) :
    a/x^j ≤ 1/x^i := by
  have hx := h.pos
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right ha (by positivity)).trans
    (by rw [←pow_succ']; exact h.pow_le hi)

lemma Huge.inv_tiny (h : Huge x) {a : ℝ} (ha : a ≤ x) (hi : 0 < i) :
    a * (1/x^i) ≤ 1 := by
  rw [mul_one_div]
  exact (div_le_one (pow_pos h.pos _)).mpr (ha.trans (h.higher hi))

lemma Scale.total (s : Scale x k R) :
    rent x k + 2*fracTail (cut R) ≤ k/x^300 := by
  have ht := s.fee_tail
  have hk := s.pos
  have hu := s.huge.inv_power (by linarith only [s.huge.hi] : 3 ≤ x) (by decide : 300 < 400)
  have hh := mul_le_mul_of_nonneg_left hu hk.le
  unfold rent at *
  rw [←mul_div_assoc, mul_one_div] at hh
  linarith only [ht,hh,show (k:ℝ)*3/x^400=3*((k:ℝ)/x^400) by ring]

lemma Scale.relative (s : Scale x k R) :
    (rent x k + 2*fracTail (cut R))/(R/2) ≤ 1/x^290 := by
  have hx := s.huge.pos
  have hk := s.pos
  have hr := s.rpos
  refine ((div_le_div_of_nonneg_right s.total (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (div_le_div_of_nonneg_right s.low (by norm_num)))).trans ?_
  field_simp
  exact le_trans (by norm_num : (2:ℝ) ≤ 10^12) (s.huge.hi.trans (s.huge.higher (by decide)))

lemma Scale.ratio_cost (s : Scale x k R) :
    432*toll x + 2*((rent x k + 2*fracTail (cut R))/(R/2)) ≤ 1/x^250 := by
  have hx := s.huge.pos
  have h1 : toll x ≤ 1/x^290 := one_div_le_one_div_of_le
    (by positivity) (s.huge.pow_le (by decide))
  have he := s.huge.inv_power (by linarith only [s.huge.hi] : 434 ≤ x)
    (by decide : 250 < 290)
  rw [show (434:ℝ)/x^290=434*(1/x^290) by ring] at he
  linarith only [he,h1,s.relative]

variable {Y : ℂ → ℂ × ℂ → ℂ} {f : ℂ × ℂ → ℂ}

theorem Scale.ratio (s : Scale x k R) (h : Instance k v w)
    (hr : Rate w R (toll x) (rent x k) (cut R))
    (b : Parametric Y tagStep R (toll x)) :
    RelErr (amp (Y 1) tagStep w (cut R)) (amp (Y 0) tagStep v (cut R)) (1/x^250) :=
  (b.split h hr (s.relative.trans
    (one_div_le_one_div_of_le (by norm_num)
      (le_trans (by linarith only [s.huge.hi]) (s.huge.higher (by decide)))))).mono s.ratio_cost

theorem Scale.log_amp (s : Scale x k R) (b : Profile f tagStep R (toll x)) (hf : f 0 = 0)
    (hr : Rate v R (toll x) (rent x k) (cut R)) :
    ‖ampLog f tagStep v (cut R)‖ ≤ k/x^300 :=
  (b.log_bound hr hf).trans s.total

end
end Prism

