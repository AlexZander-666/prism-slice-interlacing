import Prism.SmoothExp
open Metric Real Finset
namespace Prism
noncomputable section
variable {x y R M r : ℝ} {k n j s c i : ℕ} {z a b t w u : ℂ} {Z U : ℂ × ℂ} {v l : List ℕ}

variable {f : ℂ → ℂ}

lemma disk_pair (hr : 0 < r) (hf : ∀ w : ℂ, ‖w‖ ≤ 2*r → DifferentiableAt ℂ f w ∧ ‖f w‖ ≤ M)
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖f b-f a‖ ≤ M/r * ‖b-a‖ := by
  have hh : ∀ z ∈ closedBall (0:ℂ) r, ‖z‖ ≤ r :=
    fun z hz ↦ by simpa only [mem_closedBall,dist_zero_right] using hz
  have hd : ∀ z ∈ closedBall (0:ℂ) r, ‖deriv f z‖ ≤ M/r :=
    fun z hz ↦ disk_deriv hr (fun t ht ↦ hf t (by linarith only [hh z hz, ht,norm_sub_norm_le t z]))
  exact (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ (hf z (by linarith only [hr,hh z hz])).1) hd
    (by rwa [mem_closedBall,dist_zero_right]) (by rwa [mem_closedBall,dist_zero_right])

lemma softLog_lip (ha : ‖a‖ ≤ 1/100) (hb : ‖b‖ ≤ 1/100) :
    ‖softLog b-softLog a‖ ≤ 10*‖b-a‖ := by
  have hh := disk_pair (by norm_num : (0:ℝ) < 1/100) (f:=softLog)
    (fun _ hz ↦ ⟨softLog_analytic (hz.trans (by norm_num)),softLog_tiny hz⟩) ha hb
  norm_num at hh
  exact hh


end
end Prism

