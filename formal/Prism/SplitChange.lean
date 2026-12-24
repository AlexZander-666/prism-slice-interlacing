import Prism.RelErr
import Prism.Target
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {z y : E} {f : E → ℂ} {a : ℕ → E} {F G : E → ℂ⟦X⟧}
variable {v w : List ℕ} {c h m n : ℕ} {R x u : ℝ}

variable {p q M : ℝ} {g : E → ℂ} {k : ℕ}

omit [NormedSpace ℂ E] in
lemma amp_perm (f : E → ℂ) (a : ℕ → E) (m : ℕ) (he : v.Perm w) :
    amp f a v m = amp f a w m := by rw [amp,amp,zed_perm f a he]

lemma Rate.perm (r : Rate v R p M m) (he : v.Perm w) : Rate w R p M m :=
  ⟨fun d hd ↦ r.positive d (he.mem_iff.mpr hd), r.large, r.small,
    by rw [←he.length_eq];exact r.pay, r.budget, r.fit⟩

lemma Rate.parent (r : Rate w R p M m) (h : Instance k v w) (hp : 0 ≤ p) :
    Rate v R p M m := by
  have hh : (v.length:ℝ) ≤ w.length := Nat.cast_le.mpr (by rw [h.length];omega)
  exact ⟨h.positive,r.large,r.small,
    (mul_le_mul_of_nonneg_right hh (by positivity)).trans r.pay, r.budget,r.fit⟩

lemma Rate.rest (r : Rate (c::v) R p M m) (hp : 0 ≤ p) : Rate v R p M m := by
  simpa only [List.erase_cons_head] using r.drop hp c

lemma Profile.remove_head (b : Profile f a R p) (r : Rate (c::v) R p M m) (hf : f 0 = 0) :
    RelErr (amp f a v m) (amp f a (c::v) m) (24*p) :=
  ⟨b.nonzero r hf,by simpa only [List.erase_cons_head] using b.remove r hf List.mem_cons_self⟩

theorem Profile.split (b : Profile f a R p) (h : Instance k v w)
    (r : Rate w R p M m) (hf : f 0 = 0) :
    RelErr (amp f a w m) (amp f a v m) (216*p) :=
  let ⟨d,s,_,hv,hw⟩ := h.mark
  have hr := r.perm hw
  have hp : 24*p ≤ 1/2 := by linarith only [b.low]
  have ht := b.remove_head ((r.parent h b.fee.le).perm hv) hf
  have h1 := ((b.remove_head (hr.rest b.fee.le) hf).flip hp).chain ht
    (by linarith only [hp])
  have h2 := ((b.remove_head hr hf).flip hp).chain h1 (by linarith only [b.low])
  by rw [amp_perm f a m hv,amp_perm f a m hw];exact h2.mono (by linarith only)

theorem Profile.split_both (b : Profile f a R p) (e : Profile g a R p)
    (h : Instance k v w) (r : Rate w R p M m) (hf : f 0 = 0) (hg : g 0 = 0)
    (he : ‖ampLog g a v m - ampLog f a v m‖ ≤ q) (hq : q ≤ 1/2) :
    RelErr (amp g a w m) (amp f a v m) (432*p+2*q) :=
  have hr := r.parent h b.fee.le
  have ht := RelErr.exponent he (by linarith only [hq])
  by
    rw [e.exp_log hr hg,b.exp_log hr hf] at ht
    exact ((e.split h r hg).chain ht (by linarith only [hq])).mono (by linarith only)

end
end Prism

