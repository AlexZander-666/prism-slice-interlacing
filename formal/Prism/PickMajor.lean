import Prism.Increment
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {z y : E} {f : E → ℂ} {a : ℕ → E} {F G : E → ℂ⟦X⟧}
variable {v w : List ℕ} {c h m n : ℕ} {R x u : ℝ}

variable {d p : ℝ}

lemma Profile.pick_major (b : Profile f a R p) (hv : ∀ e ∈ v, 0 < e)
    (hd : 0 < d) (hs : spare R z h d) (hc : c ∈ v) (hh : c ≤ h)
    (hi : ∀ j < h, Spun f a R (v.erase c) j) :
    Major (pick f a v z c) (h-c) (4*d) (2*((16*p)^c/16)) := by
  have hp := hv c hc
  have hl : ∀ e ∈ v.erase c, 0 < e := fun e he ↦ hv e (List.mem_of_mem_erase he)
  have hq := b.chain_major hl hd (fun j hj ↦ hi j (by omega))
    hp (m:=h-c) (z:=z) (by rw [Nat.sub_add_cancel hh]; exact hs)
  refine major_pick (by positivity) hp hq (pick_eq f a hv hc z) ?_
  have ht := hs.le_one b.pos
  have h0 := b.fee
  have he := b.cost hp hd ht
  have hx : 1 ≤ (c:ℝ) := by exact_mod_cast hp
  have hu := mul_le_mul_of_nonneg_right hx
    (by positivity : 0 ≤ (4*(4*d))^c * ((16*p)^c/16))
  linarith only [he,hu,mul_le_of_le_one_left h0.le ht,b.low]

lemma Profile.pick_term (b : Profile f a R p) (hv : ∀ e ∈ v, 0 < e)
    (hd : 0 < d) (hs : spare R z h d) (hc : c ∈ v)
    (hi : ∀ j < h, Spun f a R (v.erase c) j) :
    ‖coeff h ((c:ℂ⟦X⟧)*X^c*pick f a v z c)‖ * (4*d)^h ≤ 32*d*p*curve h := by
  have hp := b.fee
  rw [mul_X_coeff]
  by_cases hh : c ≤ h
  · rw [if_pos hh, Complex.norm_mul, Complex.norm_natCast,mul_assoc]
    have ht := b.pick_major hv hd hs hc hh hi
    have he := ht.push (by positivity) hh
    rw [coeff_X_pow_mul',if_pos hh] at he
    have hu := mul_le_mul_of_nonneg_right (b.cost (hv c hc) hd (hs.le_one b.pos))
      (curve_pos h).le
    exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) c)).trans
      (by linarith only [hu])
  · rw [if_neg hh,norm_zero,zero_mul]
    exact mul_nonneg (by positivity) (curve_pos _).le

end
end Prism

