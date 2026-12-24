import Prism.Modes
import Prism.CubeBound
open Complex Real Finset
open scoped ComplexConjugate

/-! Remove the two extreme rays of the discrete filter. -/
namespace Prism
noncomputable section

variable {k l n j : ℕ} {u : ℝ} {c : List ℕ} {F : ℕ → ℕ → ℂ}

lemma labels_empty (F : ℕ → ℕ → ℂ) : ∀ (c : List ℕ) (j : ℕ), labels F c 0 j = 0
  | [], j => by rw [labels, if_pos rfl]
  | a::c, j => by
    rw [labels, Nat.zero_sub, labels_empty F c j, labels_empty F c (j+1), sub_zero]

lemma labels_one (hc : ∀ d ∈ c, 0 < d) (F : ℕ → ℕ → ℂ) (j : ℕ) :
    labels F c 1 j = F 1 j := by
  induction c with
  | nil => rw [labels, if_neg (by decide : (1:ℕ) ≠ 0)]
  | cons a c ih =>
    rw [labels, Nat.sub_eq_zero_of_le (show 1 ≤ a from hc a List.mem_cons_self),
      labels_empty, sub_zero, ih (fun d hd ↦ hc d (List.mem_cons_of_mem _ hd))]

lemma labels_two (hc : ∀ d ∈ c, 0 < d) (F : ℕ → ℕ → ℂ) (j : ℕ) :
    labels F c 2 j = F 2 j - (c.count 1 : ℂ) * F 1 (j+1) := by
  induction c with
  | nil => simp [labels]
  | cons a c ih =>
    have ha := hc a List.mem_cons_self
    have hc' := fun d (hd : d ∈ c) ↦ hc d (List.mem_cons_of_mem _ hd)
    rw [labels, ih hc']
    by_cases h : a = 1
    · rw [h, List.count_cons_self, Nat.cast_add, Nat.cast_one,
        show 2-1=1 from rfl, labels_one hc', add_mul,one_mul, sub_sub]
    · rw [Nat.sub_eq_zero_of_le (show 2 ≤ a by omega), labels_empty, sub_zero,
        List.count_cons_of_ne h]

lemma wave_start (k : ℕ) (u : ℝ) : wave k u 0 = pole u (π/k) := by
  simp only [wave,ray,Nat.cast_zero,mul_zero,zero_add,one_mul]

lemma wave_end (hk : 0 < k) (u : ℝ) : wave k u (k-1) = conj (pole u (π/k)) :=
  have hr : ray k (k-1) = 2*π-(π/k) := by
    rw [ray, Nat.cast_sub hk, Nat.cast_one]
    have hh : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp
    ring
  have hd : unitDir (2*π - π/k) = conj (unitDir (π/k)) := by
    rw [unitDir, ofReal_sub, sub_mul, Complex.exp_sub, ofReal_mul, ofReal_ofNat,
      Complex.exp_two_pi_mul_I, one_div, ← Complex.exp_neg, unitDir,
      ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  by rw [wave,hr,pole,pole,hd, map_inv₀,map_sub,map_one,map_mul,conj_ofReal]

lemma free_trace (hk : 0 < k) (hu : 0 < u) (n : ℕ) :
    node n (branch (u^k)) twist k 0 = (∑ i ∈ range k, (wave k u i)^n) / k := by
  simp only [node,component,pow_zero,one_mul,branch_wave hk hu,wave,pole]


def freeTail (k n : ℕ) (u : ℝ) := (∑ i ∈ Ico 1 (k-1), (wave k u i)^n) / k

lemma free_pair (hk : 2 ≤ k) (hu : 0 < u) (n : ℕ) :
    node n (branch (u^k)) twist k 0 =
      (((2*(pole u (π/k)^n).re)/k : ℝ) : ℂ) + freeTail k n u :=
  have hp : 0 < k := by omega
  have hx : ∑ i ∈ range k, (wave k u i)^n =
      (∑ i ∈ range (k-1), (wave k u i)^n) + (wave k u (k-1))^n :=
    by simpa only [Nat.sub_add_cancel hp] using
      (sum_range_succ (fun i ↦ (wave k u i)^n) (k-1))
  by
    rw [free_trace hp hu,hx,← sum_range_add_sum_Ico _ (by omega : 1 ≤ k-1),
      sum_range_one,wave_start,wave_end hp,← map_pow,add_right_comm,Complex.add_conj,
      add_div,ofReal_div,ofReal_natCast]
    rfl

lemma double_main (hu : 0 < u) (n : ℕ) :
    node n (branch (u^2)) twist 2 0 = (((pole u (π/2)^n).re : ℝ):ℂ) := by
  rw [free_pair (by decide : 2 ≤ 2) hu n, freeTail]
  norm_num

lemma single_term (hu : 0 < u) (n : ℕ) :
    node n (branch (u^2)) twist 1 1 = (((-u^2)*(1+u^2)⁻¹^n : ℝ):ℂ) :=
  have hb : branch (u^2) 1 = ((-(u^2):ℝ):ℂ) := by
    simpa only [pow_one] using branch_pow (pow_pos hu 2) (by decide : 0 < 1)
  by
    rw [node,component,sum_range_one,pow_zero,mul_one,pow_one,Nat.cast_one,div_one,hb,
      ofReal_mul,ofReal_pow,ofReal_inv,ofReal_add,ofReal_one,ofReal_neg,ofReal_pow,
      sub_neg_eq_add]

end
end Prism
