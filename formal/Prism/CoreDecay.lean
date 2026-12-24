import Prism.CoreSmall
open Metric Real Finset
namespace Prism
noncomputable section
variable {x y R M r : ℝ} {k n j s c i : ℕ} {z a b t w u : ℂ} {Z U : ℂ × ℂ} {v l : List ℕ}

lemma core_profile (g : Frame x k n) (h : Huge x) (hb : ‖b‖ ≤ 1/1000)
    (ht : ‖t‖ ≤ coreR k) : Profile (coreSheet k n b t) tagStep (coreR k) (toll x) := by
  have hk := g.positive
  refine ⟨div_pos hk (by norm_num),h.toll_pos,h.toll_small,
    fun _ hz ↦ core_hol hk hb t n hz,tagStep_zero,tag_jump_size,?_⟩
  intro c Z hz
  have hz1 : ‖Z.1‖ < coreR k := (norm_fst_le Z).trans_lt (by linarith only [hz])
  have hz2 : ‖Z.1 + 1‖ < coreR k := (norm_add_le _ _).trans_lt (by
    rw [norm_one];linarith only [norm_fst_le Z,hz])
  have hw : ‖Z.2‖ ≤ coreR k := (norm_snd_le Z).trans (by linarith only [hz])
  have hm := (Complex.abs_re_le_norm _).trans (core_marker hk hz1 hz2 hb hw
    (u:=if c=0 then 1 else 0) (by split <;> simp))
  have hu := (Complex.abs_re_le_norm _).trans (core_tilted hk hz1 hz2 hb ht)
  rw [Complex.norm_exp,tag_jump,coreSheet,coreSheet,Prod.fst_add,Prod.snd_add,
    sub_sub_sub_comm,←mul_sub,add_mul ((n:ℂ)) t,Complex.sub_re,
    sub_sub_sub_comm,Complex.sub_re,Complex.add_re]
  dsimp only
  apply (Real.exp_le_exp.mpr (show _ ≤ -(x/2) by
    linarith only [coreJ_cost g hz1 hz2 hb,zoomLog_cost hk hz1 hz2,
      (abs_le.mp hu).1,(abs_le.mp hm).1,h.hi])).trans
  exact h.toll_le (by linarith only [h.log_tiny,h.hi])

theorem core_family (g : Frame x k n) (sc : Scale x k (coreR k)) (hb : ‖b‖ ≤ 1/1000) :
    Parametric (coreSheet k n b) tagStep (coreR k) (toll x) :=
  ⟨sc.enough,fun _ ht ↦ core_profile g sc.huge hb ht,fun _ _ ↦ coreSheet_origin _ _ _ _,
    fun _ _ _ _ ↦ core_tilt _ _ _ _ _⟩


end
end Prism

