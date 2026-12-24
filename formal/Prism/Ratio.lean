import Prism.Slopes

open Finset

/-! Discrete control of the marked ratio from the tilted mean and the
    conditional moment bound. In particular the far index is unrestricted. -/

namespace Prism
noncomputable section
variable {R T f : ℕ → ℝ} {J i j k : ℕ} {v w : List ℕ} {x L : ℝ}

lemma telescope_nat_le (hf : ∀ l, |f (l+1) - f l| ≤ L) (h : i ≤ j) :
    |f i - f j| ≤ |(i : ℝ) - j| * L :=
  have hd : ∀ l, dist (f l) (f (l+1)) ≤ L := fun l ↦ by
    rw [Real.dist_eq, abs_sub_comm]
    exact hf l
  have hsum := (dist_le_Ico_sum_dist f h).trans
    (sum_le_sum (s := Ico i j) (g := fun _ ↦ L) fun l _ ↦ hd l)
  by simpa only [Real.dist_eq, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h,
    abs_sub_comm (i : ℝ), abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))] using hsum

lemma telescope_nat (hf : ∀ l, |f (l+1) - f l| ≤ L) (i j : ℕ) :
    |f i - f j| ≤ |(i : ℝ) - j| * L :=
  match le_total i j with
  | .inl h => telescope_nat_le hf h
  | .inr h => by simpa only [abs_sub_comm (f i), abs_sub_comm (i : ℝ)] using telescope_nat_le hf h


structure TiltedRatio (R T : ℕ → ℝ) (J : ℕ) (x : ℝ) : Prop where
  positive : 0 < x
  step : ∀ i, |x * (T (i+1) - T i) - 1| ≤ 1/100
  cond : ∀ j < J, ∀ i : ℕ, x * |R i - T i| ≤ (1+|(i : ℝ) - j|)/100

lemma TiltedRatio.residual (ht : TiltedRatio R T J x) (i j : ℕ) :
    |x * (T i - T j) - (i - (j : ℝ))| ≤ |(i : ℝ) - j| * (1/100) :=
  let f : ℕ → ℝ := fun l ↦ x * T l - l
  have h : ∀ l, |f (l+1) - f l| ≤ 1/100 :=
    fun l ↦ by simpa only [f, Nat.cast_add, Nat.cast_one, mul_sub,
      show x * T (l+1) - (↑l+1) - (x*T l-l) = x*T (l+1) - x*T l - 1 by ring]
      using ht.step l
  by simpa only [f, show x * T i - i - (x*T j - j) =
      x*(T i-T j)-(i-(j : ℝ)) by ring] using telescope_nat h i j

lemma nat_separated (hne : i ≠ j) : (1 : ℝ) ≤ |(i : ℝ) - j| :=
  match lt_or_gt_of_ne hne with
  | .inl h => (le_abs.mpr (.inr (by
    have hh : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith)))
  | .inr h => (le_abs.mpr (.inl (by
    have hh : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    linarith)))


lemma TiltedRatio.bound (ht : TiltedRatio R T J x) (hj : j < J) (i : ℕ) :
    |x * (R i - R j) - (i - (j : ℝ))| ≤ |(i : ℝ) - j| / 10 :=
  if h : i = j then by simp [h] else
  have he : ∀ l : ℕ, |x * (R l - T l)| ≤ (1+|(l : ℝ) - j|)/100 :=
    fun l ↦ by simpa only [abs_mul, abs_of_pos ht.positive] using ht.cond j hj l
  have he' : |x * (R j - T j)| ≤ 1/100 := by
    simpa only [sub_self, abs_zero, add_zero] using he j
  have h1 := abs_le.mp (he i)
  have h2 := abs_le.mp he'
  have h3 := abs_le.mp (ht.residual i j)
  abs_le.mpr ⟨by linarith only [h1.1, h2.2, h3.1, nat_separated h],
    by linarith only [h1.2, h2.1, h3.2, nat_separated h]⟩

lemma TiltedRatio.incr (ht : TiltedRatio R T J x) (hj : j < J) :
    9/10 ≤ x * (R (j+1) - R j) :=
  have h : |x * (R (j+1) - R j) - 1| ≤ 1/10 := by
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, abs_one] using ht.bound hj (j+1)
  by linarith only [(abs_le.mp h).1]


lemma TiltedRatio.lip (ht : TiltedRatio R T J x) (hj : j < J) (i : ℕ) :
    x * |R i - R j| ≤ 2 * |(i : ℝ) - j| :=
  have h1 := (abs_sub_le (x*(R i - R j)) (i-(j : ℝ)) 0)
  have h2 := (ht.bound hj i)
  by
    rw [sub_zero, sub_zero, abs_mul, abs_of_pos ht.positive] at h1
    linarith only [h1, h2, abs_nonneg ((i : ℝ) - j)]

/-- E12 and E13 for A and E7 and E10 for the actual marked ratio suffice to
    check every adjacent gap, in both directions. -/
theorem edge_gap_of_tilt {inv : Bool} {r : ℕ → ℝ} (h : Instance k v w)
    (hn : 2*k ≤ v.length) (hr : Radii (edgeCount inv k v.length v) J r)
    (ht : TiltedRatio (ratio inv k v w) T J ((v.length : ℝ)/k)) (hj : j < J) :
    EdgeGap inv k v w j (r j) (r (j+1)) :=
  have ha := edge_count_pos inv h.level hn h.positive
  ⟨fun hp ↦ hr.peak ha hp hj.le, hr.peak ha (Nat.succ_pos _) hj, ht.incr hj, ht.lip hj⟩

end
end Prism

