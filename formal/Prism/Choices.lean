import Prism.ScaleAmp
open Real
/-! Common numerical scale for the large-ratio estimates. -/
namespace Prism
noncomputable section
variable {x y R T : ℝ} {k n m i j : ℕ} {v w : List ℕ}

def coreR (k : ℕ) : ℝ := (k:ℝ)/10^4
def endR (k : ℕ) (x : ℝ) := (k:ℝ)/(10^4*x)

lemma core_scale (h : Huge x) (hk : 0 < k) (hs : x < 10^8 * log k) :
    Scale x k (coreR k) := by
  have ht : 10^4 ≤ x^2 := (le_trans (by norm_num) h.hi).trans (h.higher (by decide))
  refine ⟨h,?_,div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) ht,?_⟩
  · rw [←log_le_log_iff (pow_pos h.pos _) (Nat.cast_pos.mpr hk), log_pow]
    norm_num
    linarith only [hs,h.log_tiny,h.pos]
  · unfold coreR; exact div_le_self (Nat.cast_nonneg _) (by norm_num)

lemma end_scale (h : Huge x) (hk : x^10 ≤ k) : Scale x k (endR k x) := by
  have hx := h.pos
  have ht : 10^4*x ≤ x^2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [h.hi]) hx.le
  exact ⟨h,hk,div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ht,
    div_le_self (Nat.cast_nonneg _) (by linarith only [h.hi])⟩

lemma core_radius (k : ℕ) : 10^4 * coreR k = (k:ℝ) := by unfold coreR;ring
lemma end_radius (k : ℕ) (h : Huge x) : 10^4 * endR k x * x = (k:ℝ) := by
  have hx := h.pos
  unfold endR
  field_simp

lemma Scale.enough (s : Scale x k R) : 2 ≤ R := le_trans (by norm_num) s.radius

lemma Scale.slim (s : Scale x k R) (hr : 10^4*R ≤ k) :
    10^6*↑(cut R) ≤ (k:ℝ) := by linarith only [s.fit,hr]

lemma Scale.mother_rate (s : Scale (aspect k v.length) k R) (h : Instance k v w) :
    Rate v R (toll (aspect k v.length)) (rent (aspect k v.length) k) (cut R) :=
  s.rates h.positive (Nat.le_succ _)

lemma Scale.child_rate (s : Scale (aspect k v.length) k R) (h : Instance k v w) :
    Rate w R (toll (aspect k v.length)) (rent (aspect k v.length) k) (cut R) :=
  s.rates h.child_positive h.length.le

end
end Prism

