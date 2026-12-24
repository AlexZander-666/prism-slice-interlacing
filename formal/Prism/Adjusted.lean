import Prism.CountFloor

/-! Both edge sequences have the same binomial bounds with the appropriate residue. -/
namespace Prism
noncomputable section

variable {k n j : ℕ} {v w : List ℕ}

def overhang (k n : ℕ) := (n ⌈/⌉ k)*k - n
def residue (inv : Bool) (k n : ℕ) := if inv then overhang k n else 0

def markedSeq (inv : Bool) (k : ℕ) (v w : List ℕ) (j : ℕ) : ℝ :=
  v.length * (edgeCount inv k v.length w j -
    if inv then 0 else edgeCount inv k v.length v j)

lemma ceil_three (hk : 2 ≤ k) (hn : 3*k ≤ n) : 3 ≤ n ⌈/⌉ k :=
  have h : ¬ n ⌈/⌉ k ≤ 2 := fun h ↦ by
    have hi := (ceilDiv_le_iff_le_mul (by omega : 0 < k)).mp h
    omega
  by omega

lemma residue_lt (inv : Bool) (hk : 2 ≤ k) (hn : 3*k ≤ n) :
    residue inv k n < k :=
  have h := ceil_three hk hn
  have hl : k*(n ⌈/⌉ k-1) < n :=
    lt_of_not_ge fun ha ↦
      have hh := (ceilDiv_le_iff_le_mul (by omega : 0 < k)).mpr ha
      by omega
  by
    rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm] at hl
    unfold residue overhang
    split <;> omega


lemma adjusted_closed (h : Instance k v w) (j : ℕ) :
    CoeffBounds v.length (k*j) (edgeCount false k v.length v j)
      (markedSeq false k v w j) :=
  have hb := bounded_fibre (e := 0) (m := j) (t := (j:ℤ)*k) h (by decide)
    (by simp) (k*j) (fun ht ↦ by have := Nat.pos_of_mul_pos_left ht; omega)
    (by simp [mul_comm])
  by simpa [edgeCount, closedSeq, markedSeq, count] using hb

lemma adjusted_open (h : Instance k v w) (hn : 3*k ≤ v.length) (j : ℕ) :
    CoeffBounds v.length (k*j+overhang k v.length) (edgeCount true k v.length v j)
      (markedSeq true k v w j) :=
  let a := v.length ⌈/⌉ k
  have ha : 3 ≤ a := ceil_three h.level hn
  have hm : 0 < j+a := by omega
  have hk : 2 ≤ k := h.level
  have ht : v.length ≤ a*k := (codegree_bounds hk (by omega : 2*k ≤ v.length)).2.2
  have hi : (↑(j+a : ℕ):ℤ)*k - ↑(1*v.length:ℕ) = ↑(k*j+overhang k v.length:ℕ) := by
    rw [← Nat.cast_mul, Nat.add_mul, Nat.mul_comm j, Nat.one_mul]
    dsimp only [overhang, a] at *
    omega
  have hb := bounded_fibre (e := 1) (m := j+a) h (by decide) (by omega)
    (k*j+overhang k v.length) (fun _ ↦ by omega) hi
  by simpa only [edgeCount, markedSeq, if_true, openSeq, if_pos (Int.natCast_pos.mpr hm),
    Int.toNat_natCast, count, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero, a] using hb

theorem adjusted_bounds (inv : Bool) (h : Instance k v w)
    (hn : 3*k ≤ v.length) (j : ℕ) :
    CoeffBounds v.length (k*j+residue inv k v.length) (edgeCount inv k v.length v j)
      (markedSeq inv k v w j) :=
  match inv with
  | false => adjusted_closed h j
  | true => adjusted_open h hn j

end
end Prism

