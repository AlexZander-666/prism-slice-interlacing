import Prism.Profile
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {z y : E} {f : E → ℂ} {a : ℕ → E} {F G : E → ℂ⟦X⟧}
variable {v w : List ℕ} {c h m n : ℕ} {R x u : ℝ}

variable {d p : ℝ}

lemma Profile.chain_major (b : Profile f a R p) (hv : ∀ e ∈ v, 0 < e)
    (hd : 0 < d) (hi : ∀ j ≤ m, Spun f a R v j) (hc : 0 < c)
    (hs : spare R z (m+c) d) :
    Major (changeZ f a v z (a c)) m (4*d) ((16*p)^c/16) := by
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases h : c = 0
    · subst c
      simpa only [b.zero,sub_zero,zero_add,pow_one,show 16*p/16=p by ring]
        using b.jump_major hv hd hs hi 0
    have hl := ih (by omega) (hs.down (by omega))
    have hm : spare R (z+a c) (m+1) d := by
      have hh := hs.trans (by omega) (b.size c)
      rw [show m+(c+1)-c=m+1 by omega] at hh
      exact hh
    have hu := b.jump_major hv hd hm hi c
    have he := hl.mul (by positivity) hu
    rw [←changeZ_add hv, add_sub_cancel] at he
    rw [pow_succ]
    convert he using 1
    ring

lemma small_power (hp : 0 ≤ p) (hl : p ≤ 1/10^6) (hc : 0 < c) :
    (c:ℝ)*(256*p)^c ≤ 256*p := by
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases h : c = 0
    · simp [h]
    have he := ih (by omega)
    have ht : 1 ≤ (c:ℝ) := by exact_mod_cast (show 1 ≤ c by omega)
    have hx : ((c:ℝ)+1)*(256*p) ≤ c := by
      have hh := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (c:ℝ)+1)
      linarith only [hh,ht]
    rw [Nat.cast_add_one,pow_succ,mul_left_comm, mul_comm ((256*p)^c)]
    exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans he

lemma Profile.cost (b : Profile f a R p) (hc : 0 < c) (hd : 0 < d) (hl : d ≤ 1) :
    (c:ℝ)*(4*(4*d))^c * ((16*p)^c/16) ≤ 16*d*p := by
  have hp := b.fee
  have hh := small_power hp.le b.low hc
  have hv := pow_le_pow_of_le_one hd.le hl hc
  rw [pow_one] at hv
  have ht := mul_le_mul hh hv (by positivity) (by positivity)
  rw [show 4*(4*d)=16*d by ring,mul_pow]
  rw [show 256*p = 16*(16*p) by ring, mul_pow] at ht
  linarith only [ht]

end
end Prism

