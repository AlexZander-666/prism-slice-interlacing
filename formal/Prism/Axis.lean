import Prism.PhaseLaw

open Real

/-! The grid on the negative real polynomial axis. -/
namespace Prism
noncomputable section

variable {k n : ℕ} {u v t θ : ℝ}

def principal (k : ℕ) (t : ℝ) : ℝ := (-t)^((k:ℝ)⁻¹)
def axis (k n : ℕ) (θ t : ℝ) : ℝ := n * phi θ (principal k t)

lemma principal_pos (k : ℕ) (ht : t < 0) : 0 < principal k t :=
  rpow_pos_of_pos (neg_pos.mpr ht) _

lemma principal_pow (hk : 0 < k) (ht : t < 0) : principal k t ^ k = -t :=
  rpow_inv_natCast_pow (neg_pos.mpr ht).le hk.ne'

lemma principal_exact (hk : 0 < k) (hu : 0 < u) : principal k (-(u^k)) = u := by
  rw [principal, neg_neg, pow_rpow_inv_natCast hu.le hk.ne']

lemma principal_inv (hk : 0 < k) (hu : 0 < u) : principal k (-(u^k))⁻¹ = u⁻¹ := by
  rw [inv_neg, ← inv_pow, principal_exact hk (inv_pos.mpr hu)]

lemma principal_anti (hk : 0 < k) (hu : u < v) (hv : v < 0) :
    principal k v < principal k u :=
  Real.rpow_lt_rpow (neg_pos.mpr hv).le (neg_lt_neg hu)
    (inv_pos.mpr (Nat.cast_pos.mpr hk))

lemma axis_cont (k n : ℕ) (θ : ℝ) : ContinuousOn (axis k n θ) (Set.Iio 0) :=
  have hc : Continuous (principal k) :=
    (continuous_rpow_const (inv_nonneg.mpr (Nat.cast_nonneg k))).comp continuous_id.neg
  continuousOn_const.mul ((phi_cont θ).comp hc.continuousOn (fun _ ht ↦ principal_pos k ht))

lemma axis_anti (g : Sector k θ) (n : ℕ) : AntitoneOn (axis k n θ) (Set.Iio 0) :=
  have hk : 0 < k := by have := g.level; omega
  fun _ _ _ hv huv ↦ huv.eq_or_lt.elim
    (fun he ↦ he ▸ le_refl _) (fun h ↦ mul_le_mul_of_nonneg_left
      (g.phi_inc (principal_pos _ hv) (principal_anti hk h hv)).le (Nat.cast_nonneg _))


lemma deg_rotation {v : List ℕ} (g : Sector k θ) (hn : 2*k ≤ v.length) :
    v.length * (π-θ) = deg k v * π + overhang k v.length * θ :=
  let a := v.length ⌈/⌉ k
  have ha : a ≤ v.length := (codegree_bounds g.level hn).2.1
  have ht : v.length ≤ a*k := (codegree_bounds g.level hn).2.2
  by
    rw [deg, overhang, Nat.cast_sub ha, Nat.cast_sub ht, Nat.cast_mul]
    linarith only [congrArg ((a:ℝ) * ·) g.total]

lemma far_rotation {v : List ℕ} {j : ℕ} (g : Sector k θ) (hn : 2*k ≤ v.length)
    (hu : 0 < u) (hj : j ≤ deg k v) :
    axis k v.length θ (-(u^k))⁻¹ - (↑(deg k v-j:ℕ):ℝ)*π =
      -(v.length * phi θ u - (j*π+overhang k v.length*θ)) :=
  have hk : 0 < k := by have := g.level; omega
  by
    rw [axis, principal_inv hk hu, g.phi_reflect hu, Nat.cast_sub hj]
    linarith only [deg_rotation g hn]

lemma axis_point_neg (k : ℕ) (hu : 0 < u) : -(u^k) < 0 :=
  neg_neg_of_pos (pow_pos hu k)

lemma cut_order (hk : 0 < k) (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    (-(v^k))⁻¹ < -(u^k) :=
  have hh := pow_lt_one₀ hu.le hu1 hk.ne'
  have hi := (one_lt_inv₀ (pow_pos hv k)).mpr (pow_lt_one₀ hv.le hv1 hk.ne')
  by rw [inv_neg]; exact neg_lt_neg (hh.trans hi)


variable {v₀ v₁ : List ℕ} {a b : ℝ} {L R : ℕ}

/-- The analytic estimate only on the interval prescribed by its two seams. -/
def CentralControl (k : ℕ) (v w : List ℕ) (θ a b : ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → a ≤ u → b ≤ u⁻¹ →
    Coupling k v w (-(u^k)) (v.length * phi θ u)

lemma CentralControl.point (g : Sector k θ) (hc : CentralControl k v₀ v₁ θ a b)
    (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Set.Icc (-(b^k))⁻¹ (-(a^k))) :
    Coupling k v₀ v₁ t (axis k v₀.length θ t) :=
  have hk : 0 < k := by have := g.level; omega
  have hn := ht.2.trans_lt (axis_point_neg k ha)
  have hu := principal_pos k hn
  have h1 : a ≤ principal k t :=
    le_of_not_gt fun he ↦ (pow_lt_pow_left₀ he hu.le hk.ne').not_ge (by
      simpa only [principal_pow hk hn, neg_neg] using neg_le_neg ht.2)
  have h2 : principal k t ≤ b⁻¹ :=
    le_of_not_gt fun he ↦ (pow_lt_pow_left₀ he (inv_pos.mpr hb).le hk.ne').not_ge (by
      rw [principal_pow hk hn, inv_pow]
      simpa only [inv_neg, neg_le_neg_iff, neg_neg] using neg_le_neg ht.1)
  have hp := (inv_le_inv₀ (inv_pos.mpr hb) hu).mpr h2
  have hb' : b ≤ (principal k t)⁻¹ := by simpa only [inv_inv] using hp
  by simpa only [axis, principal_pow hk hn, neg_neg] using hc _ hu h1 hb'


theorem CentralControl.grid (g : Sector k θ) (hn : 2*k ≤ v₀.length)
    (hc : CentralControl k v₀ v₁ θ a b) (hj : L < deg k v₀ - R)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (hl : |v₀.length * phi θ a - L*π| ≤ 1/2)
    (hr : |v₀.length * phi θ b - (R*π+overhang k v₀.length*θ)| ≤ 1/2) :
    PhaseGrid k v₀ v₁ L (deg k v₀ - R) (-(a^k)) (-(b^k))⁻¹ (axis k v₀.length θ) :=
  have hk : 0 < k := by have := g.level; omega
  have hneg := axis_point_neg k ha
  have hs : Set.Icc (-(b^k))⁻¹ (-(a^k)) ⊆ Set.Iio (0:ℝ) := fun _ ht ↦ ht.2.trans_lt hneg
  ⟨hj, cut_order hk ha ha1 hb hb1, hneg,
    (axis_cont _ _ _).mono hs, (axis_anti g _).mono hs,
    by simpa only [axis, principal_exact hk ha] using hl,
    by rw [far_rotation g hn hb (show R ≤ deg k v₀ by omega), abs_neg]; exact hr,
    fun _ ht ↦ hc.point g ha hb ht⟩

end
end Prism

