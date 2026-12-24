import Prism.CoreAmp
open Metric Real Finset
namespace Prism
noncomputable section
variable {x y R M r : ℝ} {k n j s c i : ℕ} {z a b t w u : ℂ} {Z U : ℂ × ℂ} {v l : List ℕ}


lemma BulkFrame.variation (g : BulkFrame x k v.length) (h : Instance k v l)
    (ha : ‖a‖ ≤ 1/2000) (hb : ‖b‖ ≤ 1/2000) :
    ‖coreL k v b-coreL k v a‖ ≤ (k/x^200)*‖b-a‖ ∧
    ‖coreV k v l b-coreV k v l a‖ ≤ (1/x^200)*‖b-a‖ := by
  have h0 : (0:ℝ) < 1/2000 := by norm_num
  have he : ∀ w : ℂ, ‖w‖ ≤ 2*(1/2000) → ‖w‖ ≤ 1/1000 :=
    fun _ hw ↦ hw.trans (by norm_num)
  have hp := disk_pair h0 (f:=coreL k v) (fun z hz ↦
    ⟨(g.analytic h (he z hz)).1,(g.amps h (he z hz)).2.1⟩) ha hb
  have hc := disk_pair h0 (f:=coreV k v l) (fun z hz ↦
    ⟨(g.analytic h (he z hz)).2,(g.amps h (he z hz)).2.2⟩) ha hb
  have hx := g.scale.huge
  have hu : 2000 ≤ x := by linarith only [hx.hi]
  have h1 := hx.inv_power hu (by decide : 200 < 300)
  have h2 := hx.inv_power hu (by decide : 200 < 250)
  refine ⟨hp.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)),
    hc.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  · calc (k:ℝ)/x^300/(1/2000) = k*(2000/x^300:ℝ) := by ring
         _ ≤ k*(1/x^200:ℝ) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
         _ = k/x^200 := by ring
  · exact le_trans (by apply le_of_eq;ring) h2


end
end Prism

