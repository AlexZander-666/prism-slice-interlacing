import Prism.GuidePrice
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

def guideV (inv : Bool) (k : ℕ) (v w : List ℕ) (x a : ℝ) :=
  if quarter x ≤ a then correctionV inv k v w x (x/a) else 0

lemma guidedR_eq (inv : Bool) (k : ℕ) (v w : List ℕ) (x a : ℝ) :
    guidedR inv k v w x a = freeR inv x a * (1+guideV inv k v w x a) := by
  unfold guidedR guideV;split <;> simp

lemma guideV_small (hf : Frame x k v.length) (g : Instance k v w)
    (hx : Huge x) (a : ℝ) (inv : Bool) : |guideV inv k v w x a| ≤ 1/x^250 := by
  rw [guideV]
  split
  · exact corr_size hf g hx (by assumption) _
  · rw [abs_zero];have := hx.pos;positivity

lemma guideV_turn (hf : Frame x k v.length) (g : Instance k v w)
    (hx : Huge x) (ha : 0 ≤ a) (inv : Bool) :
    (x+a)*|guideV inv k v w x (a+1)-guideV inv k v w x a| ≤ 1/1000 := by
  have h := add_nonneg hx.pos.le ha
  by_cases hs : quarter x ≤ a
  · rw [guideV,guideV,if_pos hs,if_pos (by linarith only [hs] : quarter x ≤ a+1)]
    exact (mul_le_mul_of_nonneg_left (corr_moves hf g hx hs inv).2 h).trans (hx.turn_small hs)
  have hz : guideV inv k v w x a = 0 := if_neg hs
  rw [hz,sub_zero]
  exact (mul_le_mul_of_nonneg_left (guideV_small hf g hx _ inv) h).trans
    (hx.cross_small (le_of_not_ge hs))

lemma guidedR_step (hf : Frame x k v.length) (g : Instance k v w)
    (hx : Huge x) (ha : 0 ≤ a) (inv : Bool) :
    |x*(guidedR inv k v w x (a+1) - guidedR inv k v w x a)-1| ≤ 1/100 := by
  have he := freeR_step inv hx.pos a
  let d := guideV inv k v w x
  have hid : x*(guidedR inv k v w x (a+1) - guidedR inv k v w x a)-1 =
      d (a+1) + (x*freeR inv x a)*(d (a+1)-d a) := by
    rw [guidedR_eq,guidedR_eq]
    dsimp only [d]
    linarith only [he,congrArg (· * guideV inv k v w x (a+1)) he]
  rw [hid]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (mul_nonneg hx.pos.le (freeR_nn _ hx.pos ha))]
  have hu := (mul_le_mul_of_nonneg_right (freeR_mul inv hx.pos a) (abs_nonneg (d (a+1)-d a))).trans
    (guideV_turn hf g hx ha inv)
  have hl : |d (a+1)| ≤ 1/1000 := (guideV_small hf g hx _ _).trans
    (hx.light (by linarith only [hx.hi]) (by decide))
  linarith only [hl,hu]


end
end Prism

