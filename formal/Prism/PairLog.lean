import Prism.AllSteps
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}
variable {J : ℕ}
variable {A B N u K X Y : ℝ}

def pairX (B u : ℝ) := ((B-1-u)*(B+u))/B^2
def pairY (A u : ℝ) := ((A-u)*(A+1+u))/A^2

lemma pairX_half (hb : 0 < B) (hu : 0 ≤ u) (hs : 2*(u+1) ≤ B) : 1/2 ≤ pairX B u := by
  rw [pairX,le_div_iff₀ (by positivity)]
  exact (show 1/2*B^2 = B/2*B by ring).trans_le
    (mul_le_mul (by linarith only [hs]) (by linarith only [hu]) hb.le (by linarith only [hb,hs]))

lemma pairY_half (ha : 0 < A) (hu : 0 ≤ u) (hs : 2*(u+1) ≤ A) : 1/2 ≤ pairY A u := by
  rw [pairY,le_div_iff₀ (by positivity)]
  exact (show 1/2*A^2 = A/2*A by ring).trans_le
    (mul_le_mul (by linarith only [hs]) (by linarith only [hu]) ha.le (by linarith only [ha,hs]))

lemma log_half_sub (hx : 1/2 ≤ X) (hy : 1/2 ≤ Y) :
    log X - log Y ≤ 2*|X-Y| := by
  have hp : 0 < X := by linarith
  have hq : 0 < Y := by linarith
  rw [← log_div hp.ne' hq.ne']
  apply (log_le_sub_one_of_pos (div_pos hp hq)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hq]
  linarith only [le_abs_self (X-Y),mul_le_mul_of_nonneg_left hy (abs_nonneg (X-Y))]

lemma log_half_change (hx : 1/2 ≤ X) (hy : 1/2 ≤ Y) :
    |log X - log Y| ≤ 2*|X-Y| := abs_sub_le_iff.mpr
  ⟨log_half_sub hx hy,by rw [abs_sub_comm X];exact log_half_sub hy hx⟩

lemma pair_cancel (ha : 0 < A) (hb : 0 < B) (hn : B = A+N) (u : ℝ) :
    pairX B u - pairY A u =
      -((1/A)+(1/B)) + (u*(u+1)*N/(A*B))*(1/A+1/B) := by
  subst B
  unfold pairX pairY
  field_simp
  ring

lemma pair_close (ha : 0 < A) (hn : 0 ≤ N) (hu : 0 ≤ u) (hs : u+1 ≤ K)
    (hg : K^2*N/(A*(A+N)) ≤ 9) : |pairX (A+N) u - pairY A u| ≤ 20/A := by
  have hb := add_pos_of_pos_of_nonneg ha hn
  have hl : u*(u+1)*N/(A*(A+N)) ≤ 9 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (show u*(u+1) ≤ K^2 by
      rw [sq];exact mul_le_mul (by linarith) hs (by positivity) (by linarith)) hn)
        (by positivity)).trans hg
  have ht := one_div_le_one_div_of_le ha (show A ≤ A+N by linarith only [hn])
  have hm : 0 ≤ u*(u+1)*N/(A*(A+N))*(1/A+1/(A+N)) := by positivity
  rw [pair_cancel ha hb (rfl : A+N=A+N),show 20/A=20*(1/A) by ring,abs_le]
  constructor <;> linarith only [ht,hm,mul_le_mul_of_nonneg_right hl
    (show 0 ≤ 1/A+1/(A+N) by positivity),show 0 < 1/A by positivity]


end
end Prism

