import Prism.Scale
open Real
/-! Common numerical scale for the large-ratio estimates. -/
namespace Prism
noncomputable section
variable {x y R T : ℝ} {k n m i j : ℕ} {v w : List ℕ}

lemma Scale.kx (s : Scale x k R) : x ≤ k :=
  (s.huge.higher (by decide)).trans s.level

lemma Scale.rate (s : Scale x k R) (hv : ∀ i ∈ v, 0 < i)
    (hn : (v.length:ℝ) ≤ 2*x*k) : Rate v R (toll x) (rent x k) (cut R) := by
  have he := s.rent_small
  unfold dust at he
  refine ⟨hv,s.big,?_,s.charge hn,s.rent_small,?_⟩
  · linarith only [s.cut_low,he,s.rpos]
  · linarith only [s.fit,s.rpos]

lemma Scale.rates (s : Scale (aspect k n) k R) (hv : ∀ i ∈ v, 0 < i)
    (hn : v.length ≤ n+1) :
    Rate v R (toll (aspect k n)) (rent (aspect k n) k) (cut R) := by
  have hk := s.pos
  have he : aspect k n*k=n := div_mul_cancel₀ _ hk.ne'
  have hp : (0:ℝ)<n := (mul_pos s.huge.pos hk).trans_eq he
  have hu : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.cast_pos.mp hp
  apply s.rate hv
  rw [mul_assoc,he]
  have hh : (v.length:ℝ) ≤ n+1 := by exact_mod_cast hn
  linarith only [hu,hh]

lemma Scale.root (s : Scale x k R) : x^3 * √(k:ℝ) ≤ R := by
  have hx := s.huge.pos
  have hk := s.pos
  have hh : x^5 ≤ √(k:ℝ) :=
    le_sqrt_of_sq_le (by rw [←pow_mul];exact s.level)
  apply le_trans _ s.low
  rw [le_div_iff₀ (by positivity),mul_right_comm, ←pow_add]
  exact (mul_le_mul_of_nonneg_right hh (sqrt_nonneg _)).trans_eq (by rw [←sq,sq_sqrt hk.le])

lemma Scale.log_room (s : Scale x k R) : 10^12 * log k ≤ cut R := by
  have h₁ := (s.huge.lower.trans (s.huge.higher (by decide : 0 < 3)))
  linarith only [mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg (k:ℝ)),
    log_bound_sqrt s.pos.le, s.root, s.cut_low, sqrt_nonneg (k:ℝ)]

lemma Scale.tiny (s : Scale x k R) {T : ℝ} (h : cut R ≤ 100*T) :
    exp (-T) ≤ 1/(k:ℝ)^1000 := by
  rw [exp_neg,one_div]
  apply inv_anti₀ (pow_pos s.pos _)
  rw [←exp_log (pow_pos s.pos _),log_pow,exp_le_exp]
  norm_num
  linarith only [s.log_room,h,Nat.cast_nonneg (α:=ℝ) (cut R)]

lemma Scale.fee_tail (s : Scale x k R) : fracTail (cut R) ≤ rent x k := by
  have hx := s.huge.pos
  have hk := s.pos
  apply le_trans (s.tiny (T:=↑(cut R)/4) (by linarith only [Nat.cast_nonneg (α:=ℝ) (cut R)]))
  rw [rent]
  field_simp
  exact (s.huge.pow_le (by decide : 400 ≤ 1001)).trans (pow_le_pow_left₀ hx.le s.kx _)

end
end Prism

