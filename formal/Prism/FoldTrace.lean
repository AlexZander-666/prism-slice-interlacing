import Prism.KeepAtom
open Metric Real Finset
namespace Prism
noncomputable section
variable {x u y r B D : ℝ} {k n m l j s i p : ℕ} {v w c : List ℕ} {inv : Bool}
variable {N : ℕ} {P Q z t : ℂ}

open scoped ComplexConjugate
lemma fold_outside {f : ℕ → ℂ} (hh : 2*m ≤ l) :
    ∑ i ∈ range l, f i =
      ∑ i ∈ Ico m (l-m), f i + ∑ i ∈ range m, f i + ∑ i ∈ range m, f (l-1-i) := by
  have ht : ∑ i ∈ Ico (l-m) l, f i = ∑ i ∈ range m, f (l-1-i) := by
    refine sum_bij' (fun i _ ↦ l-1-i) (fun i _ ↦ l-1-i)
      (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    · rw [mem_Ico] at hi
      rw [mem_range];omega
    · rw [mem_range] at hi
      rw [mem_Ico];omega
    · rw [mem_Ico] at hi;omega
    · rw [mem_range] at hi;omega
    · rw [mem_Ico] at hi
      congr 1;omega
  rw [←sum_range_add_sum_Ico f (Nat.sub_le l m), ht, ←sum_range_add_sum_Ico f (by omega : m ≤ l-m),
    add_comm (∑ i ∈ range m, f i)]

def keepSum (k N : ℕ) (u : ℝ) (s j : ℕ) :=
  ∑ i ∈ range (band k), keepTag k N u i s j

lemma Thin.trace_split (g : Thin k n u) (hs : s ≤ coreH k) (N j : ℕ) :
    rawTag k N u s j = omitTag k N u s j + keepSum k N u s j + conj (keepSum k N u s j) := by
  have hl := (g.half hs).2
  have hh := g.short hs
  have hi : ∀ i ∈ range (band k), i < k-s := fun i hi ↦ by rw [mem_range] at hi;omega
  rw [rawTag,if_neg hl.ne',omitTag,if_pos hs,traceRow,node_sum,fold_outside hh,
    add_div,add_div,farMean,keepSum,map_sum]
  simp only [Finset.sum_div]
  have hx : ∑ i ∈ range (band k), atom k (k-s) N j i u / (↑(k-s:ℕ):ℂ) =
      ∑ i ∈ range (band k), keepTag k N u i s j :=
    sum_congr rfl fun i hi ↦ g.keep_atom hs (mem_range.mp hi) N j
  rw [hx]
  congr 1
  refine sum_congr rfl fun i hi' ↦ ?_
  rw [←g.keep_atom hs (mem_range.mp hi'),atom_flip hl (hi _ hi'),map_div₀,map_natCast]

lemma Thin.trace_all (g : Thin k n u) (N s j : ℕ) :
    rawTag k N u s j = omitTag k N u s j + keepSum k N u s j + conj (keepSum k N u s j) := by
  by_cases hs : s ≤ coreH k
  · exact g.trace_split hs N j
  have ht : keepSum k N u s j = 0 := by simp [keepSum,keepTag,cutTag,hs]
  rw [ht,omitTag,if_neg hs,map_zero,add_zero,add_zero]


end
end Prism

