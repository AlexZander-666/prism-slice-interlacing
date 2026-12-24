import Prism.TagTail
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}
variable {p q L R : ℝ} {F G : ℕ → ℕ → ℂ} {f : ℂ × ℂ → ℂ}

def eta (x : ℝ) (k : ℕ) := 1/(x^100*(k+x))

lemma Huge.eta_pos (h : Huge x) (k : ℕ) : 0 < eta x k :=
  one_div_pos.mpr (mul_pos (pow_pos h.pos _) (add_pos_of_nonneg_of_pos (by positivity) h.pos))

lemma Huge.eta_le (h : Huge x) (k : ℕ) : 1000*eta x k ≤ 1 := by
  have hx := h.pos
  rw [eta,mul_one_div]
  apply (div_le_one (by positivity)).mpr
  exact (le_trans (by norm_num) h.hi).trans
    ((le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) k)).trans
      (le_mul_of_one_le_left (by positivity) (h.at_least 100)))

lemma Frame.len (g : Frame x k n) (hc : c.length ≤ n+1) :
    (c.length:ℝ) ≤ 2*x*k := by
  have hn : 2 ≤ (n:ℝ) := by exact_mod_cast g.large
  have hh : (c.length:ℝ) ≤ n+1 := by exact_mod_cast hc
  linarith only [hh,hn,g.multiple]

lemma Huge.small_bill (h : Huge x) (hk : (k:ℝ) ≤ x^10)
    (hc : (c.length:ℝ) ≤ 2*x*k) : 2*((c.length:ℝ) * toll x) ≤ eta x k := by
  have hx := h.pos
  have hh := mul_le_mul_of_nonneg_right
    (hc.trans (mul_le_mul_of_nonneg_left hk (by positivity))) h.toll_pos.le
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [toll,eta]
  refine le_trans ?_ (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (add_le_add hk (h.higher (by decide : 0 < 10))) (by positivity)))
  field_simp
  linarith only [h.hi,h.higher (by decide : 0 < 379)]

theorem Paid.direct (h : Paid (toll x) F) (hx : Huge x) (hk : (k:ℝ) ≤ x^10)
    (hc : ∀ d ∈ c, 0 < d) (hl : (c.length:ℝ) ≤ 2*x*k) (hf : F 0 0 = 1) :
    RelErr (tags F c 0 0) 1 (eta x k) := by
  have he := hx.small_bill hk hl
  have ht := mass_squeeze hx.toll_pos.le (n:=c.length) (by linarith only [he,hx.eta_le k])
  refine ⟨one_ne_zero,?_⟩
  rw [div_one,←hf]
  exact (h.not_empty hc hx.toll_pos.le (by linarith only [hx.toll_small])).trans
    (by linarith only [he,ht])

lemma Scale.tight (sc : Scale x k R) : 1/(k:ℝ)^1000 ≤ eta x k := by
  have hx := sc.huge.pos
  have hk := sc.pos
  apply one_div_le_one_div_of_le (by positivity)
  calc x^100*(k+x) ≤ (k:ℝ)^100*(k*k) := mul_le_mul (pow_le_pow_left₀ hx.le sc.kx _)
          (by nlinarith only [sc.kx,sc.huge.hi]) (by positivity) (by positivity)
       _ = (k:ℝ)^102 := by ring
       _ ≤ _ := pow_le_pow_right₀ (by linarith only [sc.kx,sc.huge.hi]) (by decide)


end
end Prism

