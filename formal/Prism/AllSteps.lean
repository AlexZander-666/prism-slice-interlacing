import Prism.FreeGain
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}
variable {J : ℕ}

lemma avgStep_price (h : Large k v.length) (g : Instance k v w) (hx : Huge (aspect k v.length))
    (inv : Bool) (i : ℕ) :
    |logStep inv k v i - freeStep inv k v.length i| ≤
      (1+freq inv k v.length (i+1))/10^6 ∧
    |logStep inv k v (i+1) - freeStep inv k v.length (i+1)| ≤
      (1+freq inv k v.length (i+1))/10^6 :=
  ⟨logStep_price h g hx inv i,
    (logStep_price h g hx inv (i+1)).trans (div_le_div_of_nonneg_right
      (add_le_add_right (freq_anti h inv (Nat.succ_pos i) (Nat.le_succ _)) _) (by norm_num))⟩

lemma logStep_drop (s : Seam inv k v.length J) (g : Instance k v w)
    (hx : Huge (aspect k v.length)) (hi : i < J) :
    7 ≤ logStep inv k v i - logStep inv k v (i+1) := by
  have h := s.large
  have ht := abscissa_ge inv k v.length (Nat.succ_pos i)
  have he := gain_size ht (s.freq_min (Nat.succ_pos i) hi) (early_rate h ht)
  have hl := he.trans (freeStep_drop h inv i)
  have ⟨ha,hb⟩ := avgStep_price h g hx inv i
  linarith only [(abs_le.mp ha).1,(abs_le.mp hb).2,hl]

lemma logStep_late (s : Seam inv k v.length J) (g : Instance k v w)
    (hx : Huge (aspect k v.length)) (hi : J ≤ i) :
    |logStep inv k v i - freeStep inv k v.length i| ≤ 1/10^5 :=
  (logStep_price s.large g hx inv i).trans (by
    linarith only [s.freq_max (hi.trans (Nat.le_succ i))])

theorem steps_full (s : Seam inv k v.length J) (g : Instance k v w)
    (hx : Huge (aspect k v.length)) : Steps (edgeCount inv k v.length v) J := by
  refine ⟨fun _ hi ↦ logStep_drop s g hx hi,fun i hi ↦ ?_⟩
  change logStep inv k v i ≤ logStep inv k v J + 1/8
  linarith only [(abs_le.mp (logStep_late s g hx hi)).2,(abs_le.mp
    (logStep_late s g hx (le_refl J))).1,freeStep_anti s.large inv hi]


end
end Prism

