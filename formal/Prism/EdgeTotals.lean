import Prism.BoxFree
import Prism.Strip
open Real Finset
namespace Prism
noncomputable section
variable {inv : Bool} {e k m n T s j i d b H : ℕ} {x y a : ℝ} {v w c : List ℕ}

def flag (inv : Bool) : ℕ := if inv then 1 else 0
def edgeT (inv : Bool) (k n j : ℕ) := k*j + residue inv k n
def edgeM (inv : Bool) (k n j : ℕ) := if inv then j+(n ⌈/⌉ k) else j
def freeR (inv : Bool) (x a : ℝ) := (↑(1-flag inv:ℕ):ℝ) + a/x
def freeL (inv : Bool) (k n j : ℕ) := log (uncapped n (edgeT inv k n j))
def edgeL (inv : Bool) (k : ℕ) (v : List ℕ) (j : ℕ) := log (edgeCount inv k v.length v j)

lemma flag_le (inv : Bool) : flag inv ≤ 1 := by unfold flag;split <;> decide

lemma edgeT_succ (inv : Bool) (k n j : ℕ) :
    edgeT inv k n (j+1) = edgeT inv k n j + k := by
  rw [edgeT,edgeT,Nat.mul_succ,Nat.add_right_comm]

lemma edgeT_eq (h : Large k n) (inv : Bool) (j : ℕ) :
    (edgeT inv k n j:ℝ) = k * abscissa inv k n j := by
  rw [edgeT,abscissa,offset,Nat.cast_add,Nat.cast_mul,mul_add,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr h.pos).ne']

lemma edgeT_frac (h : Large k n) (inv : Bool) (j : ℕ) :
    (edgeT inv k n j:ℝ)/n = abscissa inv k n j/aspect k n := by
  have hf := Frame.aspect_of h
  rw [edgeT_eq h,hf.multiple,mul_comm (k:ℝ),mul_div_mul_right _ _ hf.positive.ne']

lemma edgeRaw (h : Large k n) (inv : Bool) (j : ℕ) :
    edgeM inv k n j*k = edgeT inv k n j + flag inv*n := by
  have hh := (codegree_bounds h.level (by have := h.triple;omega : 2*k ≤ n)).2.2
  cases inv
  · simp [edgeM,edgeT,residue,flag,mul_comm]
  · simp only [edgeM,edgeT,residue,flag,if_true,overhang,Nat.one_mul,Nat.add_mul,
      Nat.mul_comm j,Nat.add_assoc,Nat.sub_add_cancel hh]

lemma edgeM_eq (h : Large k n) (inv : Bool) (j : ℕ) :
    (edgeM inv k n j:ℝ) = abscissa inv k n j + (flag inv:ℝ) * aspect k n := by
  have hf := Frame.aspect_of h
  have ht := congrArg Nat.cast (α := ℕ) (β := ℝ) (edgeRaw h inv j)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,edgeT_eq h,hf.multiple] at ht
  apply mul_right_cancel₀ hf.positive.ne'
  linarith only [ht]

lemma edgeRoom (h : Large k n) (inv : Bool) (j : ℕ) (ht : 0 < edgeT inv k n j) :
    flag inv + 1 + flag inv ≤ edgeM inv k n j := by
  cases inv
  · simp [edgeM,flag]
    exact Nat.pos_of_mul_pos_left (by simpa [edgeT,residue] using ht : 0 < k*j)
  · have h3 := ceil_three h.level h.triple
    simp only [edgeM,flag,if_true]; omega

lemma edgeWay (h : Large k n) (inv : Bool) (c : List ℕ) (j : ℕ) :
    edgeCount inv k n c j = (ways (flag inv) (edgeM inv k n j) c
      ↑(edgeT inv k n j + flag inv*n:ℕ) : ℝ) := by
  rw [← edgeRaw h, Nat.cast_mul]
  cases inv
  · simp [edgeCount,edgeM,flag,closedSeq,count]
  · have hp : 0 < j + n ⌈/⌉ k := by have := ceil_three h.level h.triple;omega
    simp only [edgeCount,edgeM,flag,openSeq,count,if_true,if_pos (Int.natCast_pos.mpr hp),
      Int.toNat_natCast]


end
end Prism

