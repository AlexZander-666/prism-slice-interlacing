import Prism.SeamAngle
import Prism.Merge
import Prism.Fixed
open Real

/-! Exact assembly of both end tests and the residual central inequality. -/
namespace Prism
noncomputable section

variable {k n J R K X : ℕ} {inv : Bool} {v w : List ℕ}

def EndEstimate (inv : Bool) (k : ℕ) (v w : List ℕ) : Prop :=
  ∀ J, Seam inv k v.length J →
    EdgeTest inv k v w (J-1) ((seamV inv k v.length J)^k)

lemma Seam.room (h : Seam false k v.length J) (g : Seam true k v.length R) :
    J < deg k v-R :=
  have hx := h.index
  have hy := g.index
  have hl := h.large.triple
  have hk := h.large.level
  have hz := deg_room (v := v) (J := max J R) hk (by omega)
  by omega

theorem joint_sign_list (h : Instance k v w) (hL : Large k v.length)
    (hs : SlowEstimate k v w) (he : ∀ inv, EndEstimate inv k v w) :
    SignList k v w :=
  have hn : 2*k ≤ v.length := by have := hL.triple; omega
  let ⟨J,hj⟩ := hL.find_seam false
  let ⟨R,hr⟩ := hL.find_seam true
  let θ := π/(k:ℝ)
  have g : Sector k θ := sector_level h.level
  have hc : CentralControl k v w θ (seamV false k v.length J) (seamV true k v.length R) :=
    fun _ hu hl hh ↦ joint_central h hL.layer hn hL.ratio hs hu (inBulk.between hj hr hu hl hh)
  have hz := hc.grid g hn (hj.room hr) hj.v_pos hj.v_lt hr.v_pos hr.v_lt
    (by simpa only [residue, Bool.false_eq_true, if_false, Nat.cast_zero, zero_mul, add_zero]
      using hj.phase g) (hr.phase g)
  signList_at_seams h hn (he false J hj) (he true R hr)
    (p := axis k v.length θ) (by
      rw [Nat.sub_add_cancel hj.positive,Nat.sub_add_cancel hr.positive]
      exact hz)

lemma large_at (hk : 10^16 ≤ k) (hx : 10^9 ≤ X) (hn : X*k ≤ n) :
    Large k n :=
  have hp : 0 < k := lt_of_lt_of_le (by norm_num) hk
  ⟨hk,(le_div_iff₀ (Nat.cast_pos.mpr hp)).mpr (by
    exact_mod_cast (Nat.mul_le_mul_right k hx).trans hn)⟩

def JointBounds (K X : ℕ) : Prop :=
  ∀ (k : ℕ) (v w : List ℕ), K ≤ k → X*k ≤ v.length → Instance k v w →
    SlowEstimate k v w ∧ ∀ inv, EndEstimate inv k v w

theorem uniform_of_bounds (hk : 10^16 ≤ K) (hx : 10^9 ≤ X) (hb : JointBounds K X) :
    UniformStrict :=
  uniform_from_joint K X fun k hK v w h hn ↦
    let ⟨hs,he⟩ := hb k v w hK hn h
    joint_sign_list h (large_at (hk.trans hK) hx hn) hs he

end
end Prism

