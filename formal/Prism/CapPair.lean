import Prism.CapDecay
open Metric Real Finset
namespace Prism
noncomputable section
variable {x y R M r : ℝ} {k n i m c : ℕ} {t a b w u z : ℂ}
variable {inv : Bool} {s j d : ℕ} {Z : ℂ × ℂ} {v l : List ℕ}

def endH (k : ℕ) (x : ℝ) := cut (endR k x)

def capAmp (inv : Bool) (k n : ℕ) (l : List ℕ) (x : ℝ) (t w : ℂ) :=
  amp (capSheet inv k n x w t) tagStep l (endH k x)

def capL (inv : Bool) (k : ℕ) (v : List ℕ) (x : ℝ) (w : ℂ) :=
  ampLog (capSheet inv k v.length x w 0) tagStep v (endH k x)

def capV (inv : Bool) (k : ℕ) (v l : List ℕ) (x : ℝ) (w : ℂ) :=
  capAmp inv k v.length l x 1 w / capAmp inv k v.length v x 0 w - 1

lemma Frame.actual (g : Frame x k n) : aspect k n = x := by
  rw [aspect,g.multiple,mul_div_cancel_right₀ _ g.positive.ne']

lemma Frame.mother (g : Frame x k v.length) (sc : Scale x k R) (h : Instance k v l) :
    Rate v R (toll x) (rent x k) (cut R) := by
  have hh := g.actual
  subst x
  exact sc.mother_rate h

lemma Frame.child (g : Frame x k v.length) (sc : Scale x k R) (h : Instance k v l) :
    Rate l R (toll x) (rent x k) (cut R) := by
  have hh := g.actual
  subst x
  exact sc.child_rate h

lemma Sliver.amps (s : Sliver x y w) (g : Frame x k v.length)
    (hk : x^10 ≤ k) (h : Instance k v l) (inv : Bool) :
    Complex.exp (capL inv k v x w) = capAmp inv k v.length v x 0 w ∧
    ‖capL inv k v x w‖ ≤ k/x^300 ∧ ‖capV inv k v l x w‖ ≤ 1/x^250 :=
  have b := s.parametric g hk inv
  have sc := end_scale s.huge hk
  have rp := g.mother sc h
  have rc := g.child sc h
  ⟨b.parent.exp_log rp (capSheet_zero _ _ _ _ _ _),
    sc.log_amp b.parent (capSheet_zero _ _ _ _ _ _) rp, (sc.ratio h rc b).bound⟩

lemma Sliver.analytic (s : Sliver x y w) (g : Frame x k v.length)
    (hk : x^10 ≤ k) (h : Instance k v l) (inv : Bool) :
    DifferentiableAt ℂ (capL inv k v x) w ∧
      DifferentiableAt ℂ (capV inv k v l x) w :=
  have b := s.parametric g hk inv
  have sc := end_scale s.huge hk
  have rp := g.mother sc h
  have rc := g.child sc h
  let Y := fun t u Z ↦ capSheet inv k v.length x u t Z
  have hp := b.parent.diff_amp (Y:=Y 0) rp (fun _ hz ↦ s.sheet_param g inv 0 hz)
  have hc := b.child.diff_amp (Y:=Y 1) rc (fun _ hz ↦ s.sheet_param g inv 1 hz)
  ⟨b.parent.diff_log (Y:=Y 0) rp (capSheet_zero _ _ _ _ _ _)
      (fun _ hz ↦ s.sheet_param g inv 0 hz),
    (hc.div hp (b.parent.nonzero rp (capSheet_zero _ _ _ _ _ _))).sub_const _⟩

end
end Prism

