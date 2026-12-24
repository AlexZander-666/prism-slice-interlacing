import Prism.CapAccuracy
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

lemma corr_size (hf : Frame x k v.length) (g : Instance k v w) (hx : Huge x)
    (ha : quarter x ≤ a) (inv : Bool) : |correctionV inv k v w x (x/a)| ≤ 1/x^250 := by
  rw [correctionV]
  split
  next hk =>
    have hp := hx.quarter_pos.trans_le ha
    have h : Sliver x (x/a) ↑(x/a) := ⟨hx,(div_pos hx.pos hp).le,
      (mul_le_mul_of_nonneg_left ha (div_pos hx.pos hp).le).trans_eq (div_mul_cancel₀ _ hp.ne'),
      by simp⟩
    exact (Complex.abs_re_le_norm _).trans (h.amps hf hk g inv).2.2
  next => rw [abs_zero]; have := hx.pos; positivity

lemma corr_moves (hf : Frame x k v.length) (g : Instance k v w) (hx : Huge x)
    (ha : quarter x ≤ a) (inv : Bool) :
    |correctionL inv k v x (x/(a+1)) - correctionL inv k v x (x/a)| ≤
      (k/x^200)*(x/(a*(a+1))) ∧
    |correctionV inv k v w x (x/(a+1)) - correctionV inv k v w x (x/a)| ≤
      (1/x^200)*(x/(a*(a+1))) := by
  have hp := hx.quarter_pos.trans_le ha
  have hq := hx.pos
  unfold correctionL correctionV
  split
  next hk =>
    have hh : x/a*quarter x ≤ x :=
      (mul_le_mul_of_nonneg_left ha (div_pos hq hp).le).trans_eq (div_mul_cancel₀ _ hp.ne')
    have hl := strip_pair hf hx hk g inv (by positivity : 0 ≤ x/(a+1))
      (div_le_div_of_nonneg_left hq.le hp (by linarith : a ≤ a+1)) hh
    have he : x/a - x/(a+1) = x/(a*(a+1)) := by field_simp;ring
    rw [he] at hl
    rw [abs_sub_comm,abs_sub_comm (capV _ _ _ _ _ _).re,←Complex.sub_re,←Complex.sub_re]
    exact ⟨(Complex.abs_re_le_norm _).trans hl.1,(Complex.abs_re_le_norm _).trans hl.2⟩
  next => rw [sub_zero,abs_zero];constructor <;> positivity

def guidedR (inv : Bool) (k : ℕ) (v w : List ℕ) (x a : ℝ) :=
  if quarter x ≤ a then freeR inv x a * (1+correctionV inv k v w x (x/a)) else freeR inv x a

def guide (inv : Bool) (k : ℕ) (v w : List ℕ) (i : ℕ) :=
  guidedR inv k v w (aspect k v.length) (abscissa inv k v.length i)

lemma freeR_step (inv : Bool) (hx : 0 < x) (a : ℝ) :
    x*(freeR inv x (a+1) - freeR inv x a) = 1 := by
  rw [freeR,freeR,add_sub_add_left_eq_sub,←sub_div,add_sub_cancel_left,mul_div_cancel₀ _ hx.ne']


end
end Prism

