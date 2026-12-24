import Prism.EndFinal
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

/-- The scale eliminated here grows like log k in the aspect ratio. -/
theorem logarithmic_strict (g : Instance k v w) (hk : 10^16 ≤ k)
    (hx : (10:ℝ)^64 ≤ aspect k v.length) (hn : 10^8 * log k ≤ aspect k v.length) :
    ChildFirst (numerator k v) (numerator k w) :=
  have h : Large k v.length := ⟨hk,le_trans (by norm_num) hx⟩
  marked_interlaces g (by have := h.triple; omega)
    (sign_of_slow g h ⟨hx⟩ (fun _ _ _ hs ↦ (not_lt.mpr hn hs.2).elim))

def linearC : ℕ := cutoff (10^16) (10^6)

lemma cutoff_form (k L t : ℕ) (h : 50*L*k^2 = t) : cutoff k L = 2^t := by
  rw [cutoff,h]

lemma linearC_exp : linearC = 2^(5*10^39) :=
  cutoff_form (10^16) (10^6) _ (by norm_num)

lemma cutoff_huge (k L : ℕ) (h : 4*64 ≤ 50*L*k^2) : 10^64 ≤ cutoff k L := by
  have he : 10^64 ≤ (2^4 : ℕ)^64 := Nat.pow_le_pow_left (by norm_num) _
  rw [←pow_mul] at he
  exact he.trans (Nat.pow_le_pow_right (by decide : 0 < 2) h)

lemma linearC_lower : 10^64 ≤ linearC := cutoff_huge (10^16) (10^6) (by norm_num)

/-- The only analytic hypothesis still needed here concerns a pair in
    the slow central regime. -/
def SlowRange : Prop :=
  ∀ (k : ℕ) (v w : List ℕ), Instance k v w → Large k v.length →
    Huge (aspect k v.length) → SlowEstimate k v w

theorem linear_of_slow (h : SlowRange) :
    ∀ (k : ℕ) (v w : List ℕ), Instance k v w → linearC*k ≤ v.length →
      ChildFirst (numerator k v) (numerator k w) := by
  apply uniform_effective (K:=10^16) (L:=10^6) (by norm_num) (by norm_num)
    (binary_digits (le_refl (10^16)) (by norm_num))
  intro k hk v w g hn
  have hq := (Nat.mul_le_mul_right _ linearC_lower).trans hn
  have ht := large_at hk (le_trans (by norm_num : 10^9 ≤ (10:ℕ)^64) le_rfl) hq
  have hx : Huge (aspect k v.length) := ⟨(le_div_iff₀ (Nat.cast_pos.mpr ht.pos)).mpr
    (by exact_mod_cast hq)⟩
  exact sign_of_slow g ht hx (h k v w g ht hx)


end
end Prism

