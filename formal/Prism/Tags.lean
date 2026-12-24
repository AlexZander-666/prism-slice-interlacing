import Prism.Amplitude
/-! Logarithmic label estimates. -/
namespace Prism
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {v w : List ℕ} {c d s j m n k i : ℕ}
variable {z : ℂ × ℂ} {f : ℂ × ℂ → ℂ} {p R M : ℝ} {F G : ℕ → ℕ → ℂ}

/-- No multiplicities are discarded. Index the subset by its capacity and size. -/
def tags (F : ℕ → ℕ → ℂ) : List ℕ → ℕ → ℕ → ℂ
  | [], s, j => F s j
  | d::v, s, j => tags F v s j - tags F v (s+d) (j+1)

lemma tags_agree (hv : ∀ d ∈ v, 0 < d) (hj : j ≤ s)
    (h : ∀ a b, s ≤ a → b ≤ a → F a b = G a b) :
    tags F v s j = tags G v s j := by
  induction v generalizing s j with
  | nil => exact h _ _ le_rfl hj
  | cons d v ih =>
    have hd := hv d List.mem_cons_self
    have he := fun e he ↦ hv e (List.mem_cons_of_mem d he)
    rw [tags,tags,ih he hj h,ih he (show j+1 ≤ s+d by omega)
      (fun a b hab hb ↦ h a b (by omega) hb)]

lemma tags_zero (v : List ℕ) (s j : ℕ) :
    tags (fun _ _ ↦ 0) v s j = 0 := by
  induction v generalizing s j with
  | nil => rfl
  | cons _ _ ih => rw [tags,ih,ih,sub_zero]

lemma tags_sub (v : List ℕ) (s j : ℕ) (F G : ℕ → ℕ → ℂ) :
    tags (fun a b ↦ F a b-G a b) v s j = tags F v s j-tags G v s j := by
  induction v generalizing s j with
  | nil => rfl
  | cons _ _ ih => rw [tags,ih,ih,tags,tags]; ring

lemma tags_mul (v : List ℕ) (s j : ℕ) (F : ℕ → ℕ → ℂ) (y : ℂ) :
    tags (fun a b ↦ y*F a b) v s j = y*tags F v s j := by
  induction v generalizing s j with
  | nil => rfl
  | cons _ _ ih => rw [tags,ih,ih,tags,mul_sub]

def tagPos (s j : ℕ) : ℂ × ℂ := (s,j)
def tagStep (d : ℕ) := tagPos d (if d = 0 then 0 else 1)

lemma tagPos_step (s j : ℕ) (hd : 0 < d) :
    tagPos s j + tagStep d = tagPos (s+d) (j+1) := by
  simp [tagStep,tagPos,hd.ne']

lemma tagPos_zero : tagPos 0 0 = 0 := by simp [tagPos]
lemma tagStep_zero : tagStep 0 = 0 := by simp [tagStep,tagPos_zero]

lemma tag_jump (c : ℕ) : tagStep (c+1) - tagStep c =
    ((1:ℂ),if c = 0 then 1 else 0) := by
  by_cases h : c = 0 <;> simp [tagStep,tagPos,h]

lemma tag_jump_size (c : ℕ) : ‖tagStep (c+1) - tagStep c‖ ≤ 1 := by
  rw [tag_jump,Prod.norm_def]
  split <;> norm_num

lemma tag_norm (hj : j ≤ s) : ‖tagPos s j‖ = s := by
  rw [tagPos,Prod.norm_def]
  simp only [Complex.norm_natCast, max_eq_left (Nat.cast_le (α:=ℝ) |>.mpr hj)]

end
end Prism

