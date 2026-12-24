import Prism.Switch

open Finset Filter Topology

/-! Anti-periodic Euler steps preserve a single change of sign, including zeros. -/
namespace Prism
noncomputable section

variable {a b : ℕ → ℝ} {σ s : ℝ} {q k i : ℕ}

def OneChange (a : ℕ → ℝ) (k : ℕ) := ∃ q σ, Switch a k q σ

def rotateStep (k : ℕ) (s : ℝ) (a : ℕ → ℝ) (i : ℕ) :=
  a i + s * if i+1 = k then -a 0 else a (i+1)

lemma Switch.advance (h : Switch a k q σ)
    (hl : ∀ i, i+1 < q → 0 ≤ σ * b i)
    (hr : ∀ i < k, q ≤ i → σ * b i ≤ 0) : OneChange b k :=
  if hp : 0 ≤ σ * b (q-1) then
    ⟨q, σ, h.sign, h.start, h.stop,
      fun i hi ↦ if he : i = q-1 then he.symm ▸ hp else hl i (by omega), hr⟩
  else
    have hn := le_of_not_ge hp
    have hright : ∀ i < k, q-1 ≤ i → σ * b i ≤ 0 :=
      fun i hi hi' ↦ if he : i = q-1 then he.symm ▸ hn else hr i hi (by omega)
    if hq : 1 < q then
      ⟨q-1, σ, h.sign, by omega, (Nat.sub_le _ _).trans h.stop,
        fun i hi ↦ hl i (by omega), hright⟩
    else
      have hk := h.start.trans_le h.stop
      ⟨k, -σ, by rw [abs_neg, h.sign], hk, le_rfl,
        fun i hi ↦ by rw [neg_mul]; exact neg_nonneg.mpr (hright i hi (by omega)),
        fun _ hi hi' ↦ (hi.not_ge hi').elim⟩


lemma OneChange.step (h : OneChange a k) (hs : 0 ≤ s) :
    OneChange (rotateStep k s a) k :=
  let ⟨q, σ, hc⟩ := h
  have hlo : ∀ i, i+1 < q → 0 ≤ σ * rotateStep k s a i :=
    fun i hi ↦ by
      rw [rotateStep, if_neg (hi.trans_le hc.stop).ne, mul_add, mul_left_comm σ s]
      exact add_nonneg (hc.left _ (Nat.lt_of_succ_lt hi)) (mul_nonneg hs (hc.left _ hi))
  have hhi : ∀ i < k, q ≤ i → σ * rotateStep k s a i ≤ 0 :=
    fun i hi hh ↦
      have h1 : σ * (if i+1 = k then -a 0 else a (i+1)) ≤ 0 :=
        if he : i+1 = k then by rw [if_pos he, mul_neg]; exact neg_nonpos.mpr (hc.left 0 hc.start)
        else by rw [if_neg he]; exact hc.right _ (by omega) (by omega)
      by
        rw [rotateStep, mul_add, mul_left_comm σ s]
        exact add_nonpos (hc.right i hi hh) (mul_nonpos_of_nonneg_of_nonpos hs h1)
  hc.advance hlo hhi

lemma OneChange.iterate (h : OneChange a k) (hs : 0 ≤ s) (N : ℕ) :
    OneChange ((rotateStep k s)^[N] a) k :=
  Nat.rec (motive := fun m ↦ OneChange ((rotateStep k s)^[m] a) k) h
    (fun m ih ↦ by rw [Function.iterate_succ_apply']; exact ih.step hs) N


lemma OneChange.limit {u : ℕ → ℕ → ℝ}
    (ht : ∀ i < k, Tendsto (fun n ↦ u n i) atTop (𝓝 (a i)))
    (h : ∀ n, OneChange (u n) k) : OneChange a k :=
  have hex : ∃ᶠ n in (atTop : Filter ℕ), ∃ q ∈ range (k+1),
      ∃ σ ∈ ({(1 : ℝ),-1} : Finset ℝ), Switch (u n) k q σ :=
    (Eventually.of_forall fun n ↦
      let ⟨q, σ, hc⟩ := h n
      have hσ : σ ∈ ({(1 : ℝ),-1} : Finset ℝ) := by
        simpa only [mem_insert, mem_singleton] using (abs_eq zero_le_one).mp hc.sign
      ⟨q, mem_range.mpr (Nat.lt_succ_of_le hc.stop), σ, hσ, hc⟩).frequently
  let ⟨q, _, hq⟩ := (frequently_exists_finset _).mp hex
  let ⟨σ, _, hf⟩ := (frequently_exists_finset _).mp hq
  let ⟨_, hs⟩ := hf.exists
  ⟨q, σ, hs.sign, hs.start, hs.stop, fun i hi ↦
    le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
      (tendsto_const_nhds.mul (ht i (hi.trans_le hs.stop)))
      (hf.mono fun _ hx ↦ hx.left _ hi),
    fun i hi hi' ↦ le_of_tendsto_of_frequently
      (tendsto_const_nhds.mul (ht i hi)) (hf.mono fun _ hx ↦ hx.right i hi hi')⟩


lemma oneChange_single (hk : 0 < k) (r : ℕ) :
    OneChange (fun i ↦ if i = r then (1 : ℝ) else 0) k :=
  ⟨k, 1, abs_one, hk, le_rfl, fun i _ ↦ by
    simp only [one_mul]
    split <;> norm_num,
    fun _ hi hi' ↦ (hi.not_ge hi').elim⟩

end
end Prism

