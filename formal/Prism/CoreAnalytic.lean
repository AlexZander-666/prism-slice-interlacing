import Prism.CoreJump
open Metric Real Finset
namespace Prism
noncomputable section
variable {x y R M r : ℝ} {k n j s c i : ℕ} {z a b t w u : ℂ} {Z U : ℂ × ℂ} {v l : List ℕ}


lemma core_hol (hk : 0 < (k:ℝ)) (hb : ‖b‖ ≤ 1/1000) (t : ℂ) (n : ℕ) (hz : ‖Z‖ < coreR k) :
    DifferentiableAt ℂ (coreSheet k n b t) Z := by
  have hz1 : ‖Z.1‖ < coreR k := (norm_fst_le Z).trans_lt hz
  have he : DifferentiableAt ℂ (fun z : ℂ × ℂ ↦ 1-z.1/k) Z := by fun_prop
  have hl : DifferentiableAt ℂ (fun z : ℂ × ℂ ↦ zoomLog k z.1) Z :=
    (he.clog (zoom_slit hk hz1)).neg
  have hr : DifferentiableAt ℂ (fun z : ℂ × ℂ ↦ zoom k z.1) Z :=
    he.inv (zoom_nonzero hk hz1)
  have hh := (softLog_analytic ((zoom_soft hk hz1 hb).trans (by norm_num))).comp Z (hr.mul_const b)
  have hs : DifferentiableAt ℂ (fun z : ℂ × ℂ ↦ coreJ k b z.1) Z :=
    hl.add (hh.sub_const (softLog b))
  exact (hl.sub ((hr.mul_const b).mul (by fun_prop : DifferentiableAt ℂ Prod.snd Z))).sub
    (hs.const_mul _)

lemma core_param (hk : 0 < (k:ℝ)) (hb : ‖b‖ ≤ 1/1000) (t : ℂ) (n : ℕ) (hz : ‖Z‖ < coreR k) :
    DifferentiableAt ℂ (fun u ↦ coreSheet k n u t Z) b := by
  have hz1 : ‖Z.1‖ < coreR k := (norm_fst_le Z).trans_lt hz
  have hr : DifferentiableAt ℂ (fun u ↦ zoom k Z.1*u) b := by fun_prop
  have hh := (softLog_analytic ((zoom_soft hk hz1 hb).trans (by norm_num))).comp b hr
  have hs : DifferentiableAt ℂ (fun u ↦ coreJ k u Z.1) b :=
    (hh.sub (softLog_analytic (hb.trans (by norm_num)))).const_add _
  exact ((hr.mul_const Z.2).const_sub _).sub (hs.const_mul _)

lemma core_tilt (k n : ℕ) (b t : ℂ) (Z : ℂ × ℂ) :
    DifferentiableAt ℂ (fun u ↦ coreSheet k n b u Z) t := by
  unfold coreSheet
  fun_prop

end
end Prism

