import Prism.CoreDecay
open Metric Real Finset
namespace Prism
noncomputable section
variable {x y R M r : ℝ} {k n j s c i : ℕ} {z a b t w u : ℂ} {Z U : ℂ × ℂ} {v l : List ℕ}

def coreH (k : ℕ) := cut (coreR k)
def coreAmp (k : ℕ) (v : List ℕ) (b : ℂ) :=
  amp (coreSheet k v.length b 0) tagStep v (coreH k)
def coreL (k : ℕ) (v : List ℕ) (b : ℂ) :=
  ampLog (coreSheet k v.length b 0) tagStep v (coreH k)
def coreV (k : ℕ) (v l : List ℕ) (b : ℂ) :=
  coreAmp k l b / coreAmp k v b - 1

lemma core_shift (k n : ℕ) (b : ℂ) :
    coreSheet k (n+1) b 0 = coreSheet k n b 1 := by
  funext Z
  rw [coreSheet,coreSheet,Nat.cast_add_one,add_zero]

structure BulkFrame (x : ℝ) (k n : ℕ) : Prop where
  frame : Frame x k n
  scale : Scale x k (coreR k)

lemma BulkFrame.family (g : BulkFrame x k n) (hb : ‖b‖ ≤ 1/1000) :
    Parametric (coreSheet k n b) tagStep (coreR k) (toll x) :=
  core_family g.frame g.scale hb

lemma BulkFrame.row (g : BulkFrame x k n) (hb : ‖b‖ ≤ 1/1000)
    (hn : v.length = n ∨ v.length = n+1) :
    Profile (coreSheet k v.length b 0) tagStep (coreR k) (toll x) := by
  rcases hn with h|h
  · rw [h];exact (g.family hb).parent
  · rw [h,core_shift];exact (g.family hb).child

lemma BulkFrame.rates (g : BulkFrame x k n) (hv : ∀ d ∈ v, 0 < d)
    (hn : v.length = n ∨ v.length = n+1) :
    Rate v (coreR k) (toll x) (rent x k) (coreH k) :=
  g.scale.rate hv (g.frame.len (by omega))

lemma BulkFrame.amps (g : BulkFrame x k v.length) (h : Instance k v l)
    (hb : ‖b‖ ≤ 1/1000) :
    Complex.exp (coreL k v b) = coreAmp k v b ∧
    ‖coreL k v b‖ ≤ k/x^300 ∧ ‖coreV k v l b‖ ≤ 1/x^250 := by
  have p := g.family hb
  have rp := g.frame.mother g.scale h
  have rc := g.frame.child g.scale h
  refine ⟨p.parent.exp_log rp (coreSheet_origin _ _ _ _),
    g.scale.log_amp p.parent (coreSheet_origin _ _ _ _) rp,?_⟩
  rw [coreV,coreAmp,h.length,core_shift]
  exact (g.scale.ratio h rc p).bound

lemma BulkFrame.analytic (g : BulkFrame x k v.length) (h : Instance k v l)
    (hb : ‖b‖ ≤ 1/1000) :
    DifferentiableAt ℂ (coreL k v) b ∧ DifferentiableAt ℂ (coreV k v l) b := by
  have p := g.family hb
  have rp := g.frame.mother g.scale h
  have rc := g.frame.child g.scale h
  let Y := fun n u Z ↦ coreSheet k n u 0 Z
  have hp := p.parent.diff_amp (Y:=Y v.length) rp (fun _ hz ↦ core_param g.frame.positive hb 0 _ hz)
  have hc := (g.row hb (.inr h.length)).diff_amp (Y:=Y l.length) rc
    (fun _ hz ↦ core_param g.frame.positive hb 0 _ hz)
  exact ⟨p.parent.diff_log (Y:=Y v.length) rp (coreSheet_origin _ _ _ _)
      (fun _ hz ↦ core_param g.frame.positive hb 0 _ hz),
    (hc.div hp (p.parent.nonzero rp (coreSheet_origin _ _ _ _))).sub_const _⟩


end
end Prism

