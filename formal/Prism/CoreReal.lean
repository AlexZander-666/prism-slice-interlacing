import Prism.CoreLip
open Metric Real Finset
namespace Prism
noncomputable section
variable {x y R M r : ℝ} {k n j s c i : ℕ} {z a b t w u : ℂ} {Z U : ℂ × ℂ} {v l : List ℕ}

open scoped ComplexConjugate

lemma soft_conj (w : ℂ) : conj (soft w) = soft (conj w) := by
  by_cases hz : w=0
  · simp [hz,soft_zero]
  rw [soft_eq hz, soft_eq (by simpa using hz : conj w ≠ 0),map_div₀,map_sub,map_one,
    ←Complex.exp_conj,map_neg]

lemma zoom_real (k s : ℕ) : conj (zoom k (s:ℂ)) = zoom k s := by
  simp [zoom]

lemma coreJ_exp (hk : 0 < (k:ℝ)) (hz : ‖z‖ < coreR k) (hb : ‖b‖ ≤ 1/1000) :
    Complex.exp (coreJ k b z) = zoom k z * (soft (zoom k z*b) / soft b) := by
  rw [coreJ,Complex.exp_add,Complex.exp_sub,zoom_exp hk hz,
    softLog_exp ((zoom_soft hk hz hb).trans (by norm_num)),softLog_exp (hb.trans (by norm_num))]

lemma coreSheet_exp (hk : 0 < (k:ℝ)) (hz : ‖z‖ < coreR k)
    (hb : ‖b‖ ≤ 1/1000) (j n : ℕ) :
    Complex.exp (coreSheet k n b 0 (z,j)) =
      zoom k z * Complex.exp (-(zoom k z*b))^j /
        (zoom k z * (soft (zoom k z*b) / soft b))^n := by
  change Complex.exp (zoomLog k z - zoom k z*b*j - ((n:ℂ)+0)*coreJ k b z) = _
  rw [add_zero,Complex.exp_sub,←Complex.exp_nat_mul,
    show (j:ℂ)* -(zoom k z*b)= -(zoom k z*b*j) by ring,
    Complex.exp_nat_mul,show zoomLog k z - zoom k z*b*j = zoomLog k z + -(zoom k z*b*j) by ring,
    Complex.exp_add,zoom_exp hk hz,coreJ_exp hk hz hb]

lemma core_grid (sc : Scale x k (coreR k)) (hy : ‖(y:ℂ)‖ ≤ 1/1000) (n : ℕ) :
    GridReal (coreSheet k n y 0) (coreH k) := by
  intro s j _ hs
  have hh : ‖(s:ℂ)‖ < coreR k := by
    rw [Complex.norm_natCast]
    exact (Nat.cast_le.mpr hs).trans_lt (show (cut (coreR k):ℝ)<coreR k by
      linarith only [sc.fit,sc.rpos])
  rw [←Complex.conj_eq_iff_im,tagPos,coreSheet_exp sc.pos hh hy]
  simp only [map_div₀,map_mul,map_pow,←Complex.exp_conj,soft_conj,zoom_real,map_neg,
    Complex.conj_ofReal]

lemma BulkFrame.positive (g : BulkFrame x k n) (hy : ‖(y:ℂ)‖ ≤ 1/1000)
    (hv : ∀ d ∈ v, 0 < d) (hn : v.length = n ∨ v.length = n+1) :
    (coreAmp k v y).im = 0 ∧ 0 < (coreAmp k v y).re :=
  have h := core_grid g.scale hy v.length
  ⟨h.real_amp hv,(g.row hy hn).positive (g.rates hv hn) (coreSheet_origin _ _ _ _) h⟩


end
end Prism

