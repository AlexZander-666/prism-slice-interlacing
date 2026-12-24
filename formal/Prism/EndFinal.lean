import Prism.PairCollect
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}
variable {J : ℕ}

lemma seam_center (s : Seam inv k v.length (j+1)) (g : Instance k v w)
    (hx : Huge (aspect k v.length)) :
    |log ((seamV inv k v.length (j+1))^k) +
        (logStep inv k v j + logStep inv k v (j+1))/2| ≤ 1/4 := by
  have hf := freeStep_pair_cost s
  dsimp only at hf
  have hr := seam_inv_eq s
  dsimp only at hr
  rw [hr,log_inv] at hf
  have ⟨h1,h2⟩ := avgStep_price s.large g hx inv j
  have he := s.freq_max (le_refl (j+1))
  rw [log_pow,abs_le]
  constructor <;> linarith only [abs_le.mp hf,abs_le.mp h1,abs_le.mp h2,he]

lemma test_at (s : Seam inv k v.length (j+1)) (g : Instance k v w)
    (hx : Huge (aspect k v.length)) :
    EdgeTest inv k v w j ((seamV inv k v.length (j+1))^k) :=
  ⟨pow_pos s.v_pos _,pow_lt_one₀ s.v_pos.le s.v_lt s.large.pos.ne',
    steps_full s g hx,seam_center s g hx,guide inv k v w,tilted_full s g hx⟩

/-- Unconditional D3–D8 for both ends under an explicit linear threshold.
    The grid's last radius is shared with the central phase comparison. -/
theorem both_ends (g : Instance k v w) (hx : Huge (aspect k v.length))
    (inv : Bool) : EndEstimate inv k v w := by
  intro J s
  cases J with
  | zero => exact (Nat.lt_irrefl _ s.positive).elim
  | succ j => exact test_at s g hx

theorem sign_of_slow (g : Instance k v w) (h : Large k v.length) (hx : Huge (aspect k v.length))
    (hs : SlowEstimate k v w) : SignList k v w :=
  joint_sign_list g h hs (both_ends g hx)


end
end Prism

