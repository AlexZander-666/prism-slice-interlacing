import Prism.Sieve
open Complex

/-! A labelled binary expansion. Matching labels in the two rows keep the
    same summation order even when caps are repeated. -/
namespace Prism
noncomputable section

variable {l r j n d : ℕ} {z ζ : ℕ → ℂ} {t : ℂ} {c : List ℕ}

def labels (F : ℕ → ℕ → ℂ) : List ℕ → ℕ → ℕ → ℂ
  | [], l, j => if l = 0 then 0 else F l j
  | a :: c, l, j => labels F c l j - labels F c (l-a) (j+1)

def state (c : List ℕ) (r l j : ℕ) (m : ℤ) : ℝ :=
  if 0 ≤ m then mixed 0 m.toNat c r (m*l-j) else 0

lemma state_initial (c : List ℕ) (l : ℕ) :
    state c 0 l 0 = closedSeq l c := by
  funext m
  by_cases hm : 0 ≤ m
  · simp only [state, closedSeq, if_pos hm, mixed, count, Nat.cast_zero, sub_zero,
      Int.toNat_of_nonneg hm]
  · rw [state, closedSeq, if_neg hm, if_neg hm]

lemma state_zero (hj : 0 < j) : state c r 0 j = fun _ ↦ 0 := by
  funext m
  rw [state, Nat.cast_zero, mul_zero]
  exact ite_eq_right_iff.mpr fun _ ↦ mixed_causal _ _ _ _ _ (by omega)

lemma state_step (d r l j : ℕ) (c : List ℕ) :
    state (d::c) r l j =
      fun m ↦ state c (r+1) l j m - state c (r+1) (l-d) (j+1) m := by
  funext m
  by_cases hm : 0 ≤ m
  · simp only [state, if_pos hm, mixed_cons (by decide : 0 ≤ 1), Nat.cast_zero,
      Nat.sub_zero, sub_zero, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hm, Nat.cast_one]
    apply congrArg (_ - ·)
    by_cases hd : d ≤ l
    · rw [Nat.cast_sub hd]
      congr 1
      ring
    · have hneg := mul_nonpos_of_nonneg_of_nonpos hm (show (l:ℤ)-d ≤ 0 by omega)
      rw [Nat.sub_eq_zero_of_le (by omega : l ≤ d), Nat.cast_zero, mul_zero,
        mixed_causal 0 m.toNat c (r+1) _ (by rw [mul_sub] at hneg; omega),
        mixed_causal 0 m.toNat c (r+1) _ (by omega)]
  · simp only [state, if_neg hm, sub_self]


lemma mixed_empty (r m : ℕ) : mixed 0 m [] r = mixed 0 1 [] r := by
  induction r with
  | zero => funext a; simp only [mixed, ways, fibre]
  | succ r ih => rw [mixed, mixed, ih]

lemma state_free (hl : 0 < l) (n j : ℕ) :
    state [] n l j = fun m ↦ mixed 0 1 [] n (m*l-j) := by
  funext m
  rw [state]
  by_cases hm : 0 ≤ m
  · rw [if_pos hm, mixed_empty]
  · have hh := mul_neg_of_neg_of_pos (lt_of_not_ge hm) (Int.natCast_pos.mpr hl)
    rw [if_neg hm, mixed_causal _ _ _ _ _ (by omega)]

lemma back_sub (f g : ℤ → ℝ) : ∀ (b : ℕ) (t : ℤ),
    back b (fun m ↦ f m - g m) t = back b f t - back b g t
  | 0, _ => rfl
  | b+1, t => by
    rw [back, back_sub _ _ b, back_sub _ _ b, back, back, sub_sub_sub_comm]

lemma back_null (b : ℕ) (t : ℤ) : back b (fun _ ↦ 0) t = 0 :=
  back_below (a := t+1) (fun _ _ ↦ rfl) b t (by omega)

structure Transversals (t : ℂ) (z ζ : ℕ → ℂ) : Prop where
  root : ∀ l, 0 < l → z l ^ l = t
  twist : ∀ l, 0 < l → IsPrimitiveRoot (ζ l) l
  safe : t ≠ 1

def node (n : ℕ) (z ζ : ℕ → ℂ) (l j : ℕ) := component l n j (z l) (ζ l)

lemma Transversals.reduce (h : Transversals t z ζ) (n : ℕ) : ∀ (c : List ℕ) (r l j : ℕ),
    r + c.length = n → (l=0 → 0<j) →
    HasSum (zTerms (back n (state c r l j)) t) (labels (node n z ζ) c l j * (1-t)^n)
  | [], r, l, j, hr, hh =>
    have hr' : r = n := hr
    if hl : l=0 then by
      rw [hl, state_zero (hh hl), labels, if_pos rfl, zero_mul]
      exact hasSum_zero.congr_fun (fun i ↦ by rw [zTerms, back_null, ofReal_zero, zero_mul])
    else
      have hp := Nat.pos_of_ne_zero hl
      by
        rw [hr', state_free hp, labels, if_neg hl]
        exact trace_sum (h.twist l hp) hp (h.root l hp) h.safe n j
  | d::c, r, l, j, hr, hh =>
    have hr' : r+1+c.length=n := by rw [List.length_cons] at hr; omega
    have hu := (h.reduce n c (r+1) l j hr' hh).sub
      (h.reduce n c (r+1) (l-d) (j+1) hr' (fun _ ↦ by omega))
    by
      rw [labels, sub_mul, state_step]
      exact hu.congr_fun (fun i ↦ by rw [zTerms, back_sub, ofReal_sub, sub_mul]; rfl)


lemma complex_sum (P : Polynomial ℝ) (a : ℝ) :
    HasSum (fun m : ℕ ↦ (P.coeff m : ℂ) * (a:ℂ)^m) ((P.eval a : ℝ) : ℂ) := by
  rw [Polynomial.eval_eq_sum_range, ofReal_sum]
  simp only [ofReal_mul,ofReal_pow]
  exact hasSum_sum_of_ne_finset_zero fun i hi ↦ by
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le
      (le_of_not_gt (mt Finset.mem_range.mpr hi))), ofReal_zero, zero_mul]

lemma closed_back (hl : 0 < l) (hn : l < c.length) (hc : ∀ d ∈ c, 0 < d)
    (i : ℕ) : (numerator l c).coeff i = back c.length (closedSeq l c) i :=
  coeff_num (closed_causal l c) (fun t ht ↦ (numerator_dual hl hn hc t).trans
    (back_below (a := 1) (f := openSeq l c)
      (fun m hm ↦ if_neg (by omega : ¬ 0 < m)) c.length _ (by omega))) i

theorem Transversals.value {a : ℝ} (h : Transversals a z ζ)
    (hl : 0 < l) (hn : l < c.length) (hc : ∀ d ∈ c, 0 < d) :
    (((numerator l c).eval a / (1-a)^c.length : ℝ) : ℂ) =
      labels (node c.length z ζ) c l 0 :=
  have he := h.reduce c.length c 0 l 0 (Nat.zero_add _) (by omega)
  have hh := complex_sum (numerator l c) a
  have hz : (1-(a:ℂ))^c.length ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h.safe.symm)
  by
    rw [state_initial] at he
    rw [ofReal_div, ofReal_pow, ofReal_sub, ofReal_one, div_eq_iff hz]
    exact (hh.congr_fun (g := zTerms (back c.length (closedSeq l c)) a)
      (fun i ↦ by rw [zTerms, closed_back hl hn hc])).unique he

end
end Prism
