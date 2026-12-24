import Prism.FreeLift
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.PowerSeries.Trunc

open Polynomial

/-! The degree and reciprocity mechanism for the formal power-series numerator. -/
namespace Prism
noncomputable section

/-- Coefficients after multiplication by (1-X)^n, using extension by zero
    at negative indices for power series. -/
def back : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0, f, t => f t
  | n+1, f, t => back n f t - back n f (t-1)

lemma back_eval (P : ℝ[X]) : ∀ (n : ℕ) (t : ℤ),
    back n (fun z ↦ P.eval (z : ℝ)) t =
      (fwdDiff (1 : ℝ))^[n] P.eval ((t : ℝ)-n)
  | 0, t => by simp [back]
  | n+1, t => by
    rw [back, back_eval P n, back_eval P n, Function.iterate_succ_apply', fwdDiff]
    grind

lemma back_reflect (f g : ℤ → ℝ) (a : ℝ) : ∀ (n : ℕ) (t : ℤ),
    back n (fun z ↦ f z - a * g (-z)) t =
      back n f t - a * (-1 : ℝ)^n * back n g (n-t)
  | 0, t => by simp [back]
  | n+1, t => by
    rw [back, back_reflect f g a n, back_reflect f g a n, back, back, pow_succ,
      Nat.cast_add, Nat.cast_one, show (n : ℤ)-(t-1) = n+1-t by omega,
      show (n : ℤ)+1-t-1 = n-t by omega]
    ring

variable {n : ℕ} {f g : ℤ → ℝ} {P : ℝ[X]}

theorem back_dual (hd : P.natDegree < n)
    (h : (fun z ↦ f z - (-1 : ℝ)^n * g (-z)) = fun z : ℤ ↦ P.eval (z : ℝ)) (t : ℤ) :
    back n f t = back n g (n-t) :=
  have hr := back_reflect f g ((-1 : ℝ)^n) n t
  by
    rw [h, back_eval, fwdDiff_iter_eq_zero_of_degree_lt hd, Pi.zero_apply,
      ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at hr
    exact sub_eq_zero.mp hr.symm

lemma back_below {a : ℤ} (hf : ∀ t < a, f t = 0) :
    ∀ (n : ℕ) (t : ℤ), t < a → back n f t = 0
  | 0, t, ht => hf t ht
  | n+1, t, ht => by
    rw [back, back_below hf n t ht, back_below hf n (t-1) (by omega), sub_self]

lemma back_at {a : ℤ} (hf : ∀ t < a, f t = 0) : ∀ n : ℕ, back n f a = f a
  | 0 => rfl
  | n+1 => by
    rw [back, back_at hf n, back_below hf n (a-1) (by omega), sub_zero]

/-- The formal power series with the specified coefficients. -/
def gen (f : ℤ → ℝ) : PowerSeries ℝ := PowerSeries.mk fun i ↦ f i

/-- Multiplication by 1-X exactly takes one backward difference. -/
lemma gen_step (hf : Causal f) :
    (1-PowerSeries.X) * gen f = gen (fun t ↦ f t - f (t-1)) :=
  PowerSeries.ext fun i ↦ match i with
  | 0 => by
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, gen,
      PowerSeries.coeff_mk, Nat.cast_zero, zero_sub, hf (-1) neg_one_lt_zero]
  | j+1 => by
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, gen,
      PowerSeries.coeff_mk, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

theorem gen_back (hf : Causal f) : ∀ n : ℕ,
    (1-PowerSeries.X)^n * gen f = gen (back n f)
  | 0 => by rw [pow_zero, one_mul, show back 0 f = f from rfl]
  | n+1 => by
    rw [pow_succ', mul_assoc, gen_back hf n, gen_step (f := back n f) (back_below hf n)]
    rfl

/-- By definition this is the polynomial truncation. Exactness follows from duality. -/
def num (n : ℕ) (f : ℤ → ℝ) : ℝ[X] :=
  PowerSeries.trunc n ((1-PowerSeries.X)^n * gen f)

lemma coeff_num (hf : Causal f) (hz : ∀ t : ℤ, n ≤ t → back n f t = 0)
    (i : ℕ) : (num n f).coeff i = back n f i := by
  rw [num, gen_back hf n, PowerSeries.coeff_trunc, gen, PowerSeries.coeff_mk]
  exact ite_eq_left_iff.mpr fun h ↦ (hz i (by omega)).symm

/-- A linked pair has no numerator terms beyond n minus the first interior index. -/
theorem dual_degree {a : ℕ} (ha : 0 < a) (han : a ≤ n) (hf : Causal f)
    (hdual : ∀ t : ℤ, back n f t = back n g (n-t))
    (hg : ∀ i : ℤ, i < a → g i = 0) (hpos : 0 < g a) :
    (num n f : PowerSeries ℝ) = (1-PowerSeries.X)^n * gen f ∧
    (num n f).natDegree = n-a ∧ (num n f).leadingCoeff = g a ∧
    (num n f).eval 0 = f 0 :=
  have hz : ∀ i : ℤ, n ≤ i → back n f i = 0 :=
    fun i hi ↦ (hdual i).trans (back_below hg n _ (by omega))
  have hc := coeff_num hf hz
  have ht : (num n f).coeff (n-a) = g a := by
    rw [hc, hdual, show (n : ℤ) - ↑(n-a : ℕ) = a by omega, back_at hg]
  have hd : (num n f).natDegree = n-a :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr
      fun i hi ↦ (hc i).trans ((hdual i).trans (back_below hg n _ (by omega))))
      (ht ▸ hpos.ne')
  ⟨PowerSeries.ext fun i ↦ by
      rw [Polynomial.coeff_coe, hc, gen_back hf n, gen, PowerSeries.coeff_mk],
    hd, by rw [leadingCoeff, hd, ht],
    by rw [← coeff_zero_eq_eval_zero, hc, Nat.cast_zero, back_at hf]⟩

/-- Ordinary and interior sequences with zero extension. -/
def closedSeq (k : ℕ) (c : List ℕ) (z : ℤ) : ℝ :=
  if 0 ≤ z then count 0 z.toNat k c else 0

def openSeq (k : ℕ) (c : List ℕ) (z : ℤ) : ℝ :=
  if 0 < z then count 1 z.toNat k c else 0

variable {k : ℕ} {c : List ℕ}

lemma closed_causal (k : ℕ) (c : List ℕ) : Causal (closedSeq k c) :=
  fun _ ht ↦ if_neg (not_le.mpr ht)

lemma seq_link_positive (m k : ℕ) (c : List ℕ) :
    closedSeq k c m - (-1 : ℝ)^c.length * openSeq k c (-(m : ℤ)) = count 0 m k c := by
  simp [closedSeq, openSeq]

lemma seq_link_negative (m k : ℕ) (c : List ℕ) (hm : 0 < m) (hn : 0 < c.length) :
    closedSeq k c (-(m : ℤ)) - (-1 : ℝ)^c.length * openSeq k c m =
      (-1 : ℝ)^(c.length-1) * count 1 m k c := by
  simp [closedSeq, openSeq, hm]
  rw [if_neg hm.ne', show (-1 : ℝ)^c.length = (-1)^(c.length-1)*(-1) from
      (congrArg ((-1 : ℝ) ^ ·) (Nat.sub_add_cancel hn).symm).trans (pow_succ _ _),
    mul_neg_one, neg_mul, zero_sub, neg_neg]

/-- Coefficient form of Ehrhart reciprocity, for every integer index. -/
theorem numerator_dual (hk : 0 < k) (hn : k < c.length) (hc : ∀ d ∈ c, 0 < d)
    (t : ℤ) :
    back c.length (closedSeq k c) t = back c.length (openSeq k c) (c.length-t) :=
  let ⟨P, hd, hcl, hop⟩ := ehrhart_extension hk hn hc
  have hlink : ∀ z : ℤ, closedSeq k c z - (-1 : ℝ)^c.length * openSeq k c (-z) =
      P.eval (z : ℝ)
    | .ofNat m => by
      simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using
        (seq_link_positive m k c).trans (hcl m).symm
    | .negSucc j => by
      simpa [Int.negSucc_eq] using
        (seq_link_negative (j+1) k c (Nat.succ_pos _) (hk.trans hn)).trans
          (hop _ (Nat.succ_pos _)).symm
  back_dual hd (funext hlink) t

end
end Prism
