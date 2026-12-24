import Prism.Vector

open Polynomial
namespace Prism
noncomputable section
variable {k n : ℕ} {c : Fin n → ℕ}

/-- Decrement the specified coordinate and adjoin a new unit coordinate. -/
def unitSplit (c : Fin n → ℕ) (i : Fin n) : Fin (n+1) → ℕ :=
  Fin.cons 1 (Function.update c i (c i-1))

theorem unitSplit_coordinates (c : Fin n → ℕ) (i : Fin n) :
    unitSplit c i 0 = 1 ∧ unitSplit c i i.succ = c i - 1 ∧
    ∀ j : Fin n, j ≠ i → unitSplit c i j.succ = c j := by
  simp only [unitSplit,Fin.cons_zero,Fin.cons_succ,Function.update_self,true_and]
  exact fun _ h ↦ Function.update_of_ne h _ _

lemma ordered_update (i : Fin n) (u : ℕ) :
    List.ofFn (Function.update c i u) = (List.ofFn c).set i.val u := by
  apply List.ext_getElem
  · simp
  · intro j hj hs
    rw [List.getElem_set,List.getElem_ofFn,List.getElem_ofFn,Function.update_apply]
    simp [Fin.ext_iff, eq_comm]

lemma original_instance (i : Fin n) (hk : 2 ≤ k) (hd : 2 ≤ c i)
    (hp : ∀ j, 0 < c j) (hs : k < ∑ j, c j) :
    Instance k (List.ofFn c) (List.ofFn (unitSplit c i)) := by
  have hi : i.val < (List.ofFn c).length := by simp
  refine ⟨hk, ?_, by simpa only [Fin.sum_ofFn] using hs, c i-1,
    (List.ofFn c).eraseIdx i.val, by omega,?_,?_⟩
  · intro d h
    obtain ⟨j,rfl⟩ := (List.mem_ofFn' _ _).mp h
    exact hp j
  · rw [Nat.sub_add_cancel (show 1 ≤ c i by omega)]
    simpa only [List.getElem_ofFn, Fin.eta] using (List.getElem_cons_eraseIdx_perm hi).symm
  · simp only [unitSplit, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, ordered_update]
    exact (List.set_perm_cons_eraseIdx hi _).cons 1

/-- The integer point series multiplied by the correct power in each dimension. -/
def sliceSeries (k : ℕ) (c : Fin n → ℕ) : PowerSeries ℝ :=
  (1-PowerSeries.X)^n * PowerSeries.mk (fun m ↦ ((lattice k m c).ncard:ℝ))

lemma series_eq (h : Normalized k (List.ofFn c)) :
    (numerator k (List.ofFn c) : PowerSeries ℝ) = sliceSeries k c := by
  rw [h.series]
  simp only [sliceSeries,List.length_ofFn,lattice_size]

/-- The large level estimate and the absolute threshold used in the paper. -/
theorem combined_certificate (k : ℕ) (v w : List ℕ) (h : Instance k v w)
    (hn : 2^(5*10^39)*k ≤ v.length ∨ (10^16 ≤ k ∧ 10^64*k ≤ v.length)) :
    Normalized k v ∧ Normalized k w ∧
    deg k w = deg k v + (if k ∣ v.length then 0 else 1) ∧
    ChildFirst (numerator k v) (numerator k w) := by
  rcases hn with hn | ⟨hk,hx⟩
  · exact split_certificate k v w h hn
  · have hl := large_at hk (by norm_num : 10^9 ≤ (10:ℕ)^64) hx
    have hg : Huge (aspect k v.length) := ⟨(le_div_iff₀ (Nat.cast_pos.mpr hl.pos)).mpr
      (by exact_mod_cast hx)⟩
    have h2 : 2*k ≤ v.length :=
      (Nat.mul_le_mul_right k (by norm_num : 2 ≤ (10:ℕ)^64)).trans hx
    exact ⟨normalized h.level h2 h.positive,
      normalized h.level (h2.trans ((Nat.le_succ _).trans_eq h.length.symm)) h.child_positive,
      h.deg_child h2, marked_interlaces h h2 (sign_of_slow h hl hg (slow_full k v w h hl hg))⟩

/-- The statement for any specified index of an arbitrary vector of capacities.
    Both actual root multisets, their exact degrees, the complete inequalities
    and the defining series are visible in the conclusion. -/
theorem uniform_linear_split (k n : ℕ) (c : Fin n → ℕ) (i : Fin n)
    (hk : 2 ≤ k) (hp : ∀ j, 0 < c j) (hs : k < ∑ j, c j) (hi : 2 ≤ c i)
    (hn : 2^(5*10^39)*k ≤ n ∨ (10^16 ≤ k ∧ 10^64*k ≤ n)) :
    ∃ (P Q : ℝ[X]) (p q : ℕ → ℝ),
      (P : PowerSeries ℝ) = sliceSeries k c ∧
      (Q : PowerSeries ℝ) = sliceSeries k (unitSplit c i) ∧
      P.natDegree = n - n ⌈/⌉ k ∧ Q.natDegree = n+1 - (n+1) ⌈/⌉ k ∧
      Q.natDegree = P.natDegree + (if k ∣ n then 0 else 1) ∧
      P.eval 0 = 1 ∧ Q.eval 0 = 1 ∧ P.Splits ∧ Q.Splits ∧
      P.roots.Nodup ∧ Q.roots.Nodup ∧
      (∀ z ∈ P.roots, z < 0) ∧ (∀ z ∈ Q.roots, z < 0) ∧
      p 0 = 0 ∧ q 0 = 0 ∧ StrictAntiOn p (Set.Iic P.natDegree) ∧
      StrictAntiOn q (Set.Iic Q.natDegree) ∧
      P.roots = ((Finset.Ioc 0 P.natDegree).image p).val ∧
      Q.roots = ((Finset.Ioc 0 Q.natDegree).image q).val ∧
      (∀ j < Q.natDegree, q (j+1) < p j) ∧ (∀ j < P.natDegree, p (j+1) < q (j+1)) := by
  have h := original_instance i hk hi hp hs
  obtain ⟨A,B,H,d,e,p,q,U,V,_,_,h1,h2⟩ := combined_certificate k _ _ h
    (by simpa only [List.length_ofFn] using hn)
  refine ⟨_,_,p,q,series_eq A,series_eq B,?_,?_,?_, A.constant,B.constant,
    U.split,V.split,U.simple,V.simple,fun _ h ↦ U.negative h,fun _ h ↦ V.negative h,
    U.zero,V.zero,?_,?_,?_,?_,?_,?_⟩
  · simpa only [List.length_ofFn] using A.degree
  · simpa only [List.length_ofFn] using B.degree
  · rw [A.degree,B.degree]
    simpa only [deg,List.length_ofFn] using H
  · rw [U.degree]; exact U.anti
  · rw [V.degree]; exact V.anti
  · rw [U.degree]; exact U.roots
  · rw [V.degree]; exact V.roots
  · rw [V.degree]; exact h1
  · rw [U.degree]; exact h2

end
end Prism
