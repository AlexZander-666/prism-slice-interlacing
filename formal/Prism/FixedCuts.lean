import Prism.Axis

open Real

/-! Explicit seam geometry for a fixed layer. -/
namespace Prism
noncomputable section

variable {k n J r : ℕ} {θ Y y : ℝ} {v w : List ℕ}

lemma Sector.endpoint_range (g : Sector k θ) (hr : r < k) (hj : 0 < J) :
    (J:ℝ)*k ≤ phaseY θ r J ∧ phaseY θ r J ≤ 2*k*(J+1:ℝ) :=
  have h1 : (J:ℝ)*k*Real.sin θ ≤ J*π+r*θ := by
    have ht := mul_le_mul_of_nonneg_left (sin_le g.pos.le)
      (show (0:ℝ) ≤ J*k by positivity)
    have he := congrArg ((J:ℝ) * ·) g.total
    linarith only [ht, he, mul_nonneg (Nat.cast_nonneg (α := ℝ) r) g.pos.le]
  have h2 : (J:ℝ)*π+r*θ ≤ 2*k*(J+1:ℝ)*Real.sin θ := by
    have ht := mul_le_mul_of_nonneg_left (sine_half g.pos.le g.half)
      (show (0:ℝ) ≤ 2*k*(J+1:ℝ) by positivity)
    have he := congrArg (fun t ↦ ((J:ℝ)+1) * t) g.total
    have hr' := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hr.le) g.pos.le
    linarith only [ht, he, hr', g.total]
  by
    rw [phaseY, if_neg (show ¬(J=0 ∧ r=0) by omega)]
    exact ⟨(le_div_iff₀ g.sin).mpr h1, (div_le_iff₀ g.sin).mpr h2⟩


lemma Sector.endpoint_error (g : Sector k θ) (fit : Fit n k Y)
    (hw : 8*Y^2 ≤ n) (hj : 0 < J) (hy : phaseY θ r J ≤ Y) :
    |n * phi θ (phaseY θ r J/n) - (J*π+r*θ)| ≤ 1/2 :=
  let y := phaseY θ r J
  have hpos : 0 < y := (by norm_num : (0:ℝ) < 1/8).trans_le (g.phaseY_bound _ _)
  have ⟨hu,h1⟩ := fit.radius_lt hpos hy
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr fit.length
  have hl : y * Real.sin θ - r*θ = J*π := g.phaseY_exact (by omega)
  have he : (n:ℝ) * (y/n * Real.sin θ) = J*π+r*θ := by
    rw [← mul_assoc, mul_div_cancel₀ _ hn.ne']
    exact sub_eq_iff_eq_add.mp hl
  have hs : (n:ℝ) * (4*(y/n)^2) ≤ 1/2 :=
    have h2 := pow_le_pow_left₀ hpos.le hy 2
    have hid : (n:ℝ) * (4*(y/n)^2) = 4*y^2/n := by field_simp
    by rw [hid, div_le_iff₀ hn]; linarith only [h2, hw]
  have hp := mul_le_mul_of_nonneg_left (g.phi_first hu h1) hn.le
  by
    rw [← he, ← mul_sub, abs_mul, abs_of_pos hn]
    exact hp.trans hs


/-- A rectangular cutoff in the central region, independent of the residue. -/
def Middle (k J : ℕ) (v w : List ℕ) : Prop :=
  ∀ u : ℝ, 0 < u → (J:ℝ)*k ≤ v.length*u → (J:ℝ)*k ≤ v.length*u⁻¹ →
    Coupling k v w (-(u^k)) (v.length * phi (π/k) u)

lemma signList_of_middle (h : Instance k v w) (hn : 3*k ≤ v.length)
    (fit : Fit v.length k Y) (hw : 8*Y^2 ≤ v.length) (hj : 0 < J)
    (hy : 2*(k:ℝ)*(J+1:ℝ) ≤ Y) (hd : J < deg k v-J)
    (hc : Middle k J v w) : SignList k v w :=
  let θ := π/(k:ℝ)
  have g : Sector k θ := sector_level h.level
  let a := fun inv ↦ edgeY inv k v.length θ J / v.length
  have hr := fun i ↦ g.endpoint_range (residue_lt i h.level hn) hj
  have hu : ∀ i, edgeY i k v.length θ J ≤ Y := fun i ↦ (hr i).2.trans hy
  have ha := fun i ↦ fit.radius_lt (g.edge_pos i v.length J) (hu i)
  have hp : 0 < (v.length:ℝ) := Nat.cast_pos.mpr fit.length
  have lower : ∀ i z, a i ≤ z → (J:ℝ)*k ≤ v.length*z := fun i z hz ↦
    (hr i).1.trans (by rw [mul_comm]; exact (div_le_iff₀ hp).mp hz)
  have hz : CentralControl k v w θ (a false) (a true) := fun u hx hl hh ↦
    hc u hx (lower false _ hl) (lower true _ hh)
  have he : ∀ i, |v.length * phi θ (a i) - (J*π+residue i k v.length*θ)| ≤ 1/2 :=
    fun i ↦ g.endpoint_error fit hw hj (hu i)
  signList_fixed h hn g fit hu hj (hz.grid g (by omega) hd
    (ha false).1 (ha false).2 (ha true).1 (ha true).2
    (by simpa only [residue, Bool.false_eq_true, if_false, Nat.cast_zero, zero_mul, add_zero]
      using he false) (he true))


lemma deg_room (hk : 2 ≤ k) (hn : 4*J+2 ≤ v.length) : J < deg k v-J :=
  have hl : v.length ≤ k * (v.length - (2*J+1)) :=
    have h := Nat.mul_le_mul_right (v.length - (2*J+1)) hk
    by omega
  have hh := (ceilDiv_le_iff_le_mul (by omega : 0 < k)).mpr hl
  by unfold deg; omega

lemma exists_fit (hk : 2 ≤ k) (Y : ℝ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    Fit n k Y ∧ 8*Y^2 ≤ n :=
  have he : 0 < tiny k^3/100 := div_pos (pow_pos (tiny_pos hk) _) (by norm_num)
  let Z := 4 * exp (4*Y)*Y^2 / (tiny k^3/100)
  let ⟨N,hu⟩ := exists_nat_gt (max (max 0 (4*Y)) (max (8*Y^2) Z))
  ⟨N, fun n hn ↦
    have hl := hu.trans_le (Nat.cast_le (α := ℝ) |>.mpr hn)
    have ⟨h₁,h₂⟩ := max_lt_iff.mp hl
    have ⟨hp,hr⟩ := max_lt_iff.mp h₁
    have ⟨hw,hz⟩ := max_lt_iff.mp h₂
    have ht := (div_lt_iff₀ he).mp hz
    ⟨⟨Nat.cast_pos.mp hp, hr.le, (div_le_iff₀ hp).mpr (by rw [mul_comm _ (n:ℝ)]; exact ht.le)⟩,
      hw.le⟩⟩


/-- Fixed k is reduced to a single estimate for the two rational functions.
    In particular neither a phase grid nor a statement on any roots is assumed. -/
def FixedMiddle (k : ℕ) : Prop :=
  ∃ J N : ℕ, 0 < J ∧ ∀ v w : List ℕ, Instance k v w → N ≤ v.length → Middle k J v w

theorem FixedMiddle.covers (hk : 2 ≤ k) (hc : FixedMiddle k) : ∃ B, Covers k B :=
  let ⟨J,N,hj,hm⟩ := hc
  let Y := 2*(k:ℝ)*(J+1:ℝ)
  let ⟨L,hl⟩ := exists_fit hk Y
  let B := L+N+4*J+2+3*k
  ⟨B, fun v w h hn ↦
    have hb : L+N+4*J+2+3*k ≤ v.length :=
      (Nat.le_mul_of_pos_right B (by omega : 0 < k)).trans hn
    have ht := hl v.length (by omega)
    signList_of_middle h (by omega) ht.1 ht.2 hj le_rfl
      (deg_room hk (by omega)) (hm v w h (by omega))⟩

end
end Prism
