import Prism.CurvePrice
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

lemma logStep_eq (inv : Bool) (k : ℕ) (v : List ℕ) (i : ℕ) :
    logStep inv k v i = edgeL inv k v (i+1) - edgeL inv k v i := rfl

lemma logStep_small (h : Large k v.length) (g : Instance k v w) (hx : Huge (aspect k v.length))
    (ha : abscissa inv k v.length i ≤ quarter (aspect k v.length)) :
    |logStep inv k v i - freeStep inv k v.length i| ≤ freq inv k v.length (i+1)/10^6 := by
  have hp := abscissa_nn inv k v.length i
  have hu : abscissa inv k v.length (i+1) ≤ 2*quarter (aspect k v.length) := by
    rw [abscissa_succ];linarith only [ha,hx.quarter_big]
  have hi := small_log h g (edge_four h hx (ha.trans (by linarith only [hx.quarter_pos])))
  have hj := small_log h g (edge_four h hx hu)
  rw [abscissa_succ] at hj
  have hs := hx.low_price (Frame.aspect_of h).positive hp ha
  have he := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp (by linarith : abscissa inv k v.length i ≤ abscissa inv k v.length i + 1) 2)
    (by positivity : 0 ≤ 4*(k:ℝ))) hx.pos.le
  rw [logStep_eq,freeStep,sub_sub_sub_comm,freq,abscissa_succ]
  exact (abs_sub _ _).trans ((add_le_add hj hi).trans
    (le_trans ((add_le_add (le_refl _) he).trans_eq (by ring)) hs))

lemma logStep_big (h : Large k v.length) (g : Instance k v w) (hx : Huge (aspect k v.length))
    (ha : quarter (aspect k v.length) ≤ abscissa inv k v.length i) :
    |logStep inv k v i - freeStep inv k v.length i| ≤
      (1+freq inv k v.length (i+1))/10^6 := by
  have hf := Frame.aspect_of h
  have hi := high_log h g hx ha
  have hj := high_log h g hx (ha.trans (abscissa_le _ _ _ (Nat.le_succ i)))
  rw [abscissa_succ] at hj
  have he := (corr_moves hf g hx ha inv).1.trans (hx.high_price hf.positive ha)
  rw [logStep_eq,freeStep,freq,abscissa_succ,abs_le]
  constructor <;> linarith only [abs_le.mp hi,abs_le.mp hj,abs_le.mp he,hx.flat k]

theorem logStep_price (h : Large k v.length) (g : Instance k v w) (hx : Huge (aspect k v.length))
    (inv : Bool) (i : ℕ) :
    |logStep inv k v i - freeStep inv k v.length i| ≤
      (1+freq inv k v.length (i+1))/10^6 :=
  match le_total (abscissa inv k v.length i) (quarter (aspect k v.length)) with
  | .inl ha => (logStep_small h g hx ha).trans (by linarith)
  | .inr ha => logStep_big h g hx ha


end
end Prism

