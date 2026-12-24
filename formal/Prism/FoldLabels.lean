import Prism.FoldTrace
open Metric Real Finset
namespace Prism
noncomputable section
variable {x u y r B D : ℝ} {k n m l j s i p : ℕ} {v w c : List ℕ} {inv : Bool}
variable {N : ℕ} {P Q z t : ℂ}

open scoped ComplexConjugate
variable {F G : ℕ → ℕ → ℂ}

lemma raw_labels (k N : ℕ) (u : ℝ) (c : List ℕ) (s j : ℕ) :
    labels (traceRow k N u) c (k-s) j = tags (rawTag k N u) c s j := by
  induction c generalizing s j with
  | nil => rfl
  | cons d c ih => rw [labels,tags,Nat.sub_sub,ih,ih]

lemma tags_add (c : List ℕ) (s j : ℕ) (F G : ℕ → ℕ → ℂ) :
    tags (fun a b ↦ F a b + G a b) c s j = tags F c s j + tags G c s j := by
  induction c generalizing s j with
  | nil => rfl
  | cons _ _ ih => rw [tags,tags,tags,ih,ih];ring

lemma tags_conj (c : List ℕ) (s j : ℕ) (F : ℕ → ℕ → ℂ) :
    tags (fun a b ↦ conj (F a b)) c s j = conj (tags F c s j) := by
  induction c generalizing s j with
  | nil => rfl
  | cons _ _ ih => rw [tags,tags,ih,ih,map_sub]

lemma tags_sum (c : List ℕ) (s j m : ℕ) (F : ℕ → ℕ → ℕ → ℂ) :
    tags (fun a b ↦ ∑ i ∈ range m, F i a b) c s j =
      ∑ i ∈ range m, tags (F i) c s j := by
  induction c generalizing s j with
  | nil => rfl
  | cons _ _ ih => simp only [tags,ih,sum_sub_distrib]

lemma Thin.tags_full (g : Thin k n u) (hv : ∀ d ∈ c, 0 < d) (hn : n ≤ c.length) :
    (rowValue k c u:ℂ) =
      tags (omitTag k c.length u) c 0 0 +
        tags (keepSum k c.length u) c 0 0 + conj (tags (keepSum k c.length u) c 0 0) := by
  have he : rawTag k c.length u = fun s j ↦
      omitTag k c.length u s j + keepSum k c.length u s j + conj (keepSum k c.length u s j) :=
    funext fun _ ↦ funext fun _ ↦ g.trace_all _ _ _
  have hh := raw_labels k c.length u c 0 0
  rw [Nat.sub_zero,he,tags_add,tags_add,tags_conj] at hh
  rw [row_trace (le_trans (by norm_num) g.large.layer) (g.size.trans hn) hv g.pos,hh]

lemma keepTag_sum (hv : ∀ d ∈ c, 0 < d) (k i : ℕ) (u : ℝ) :
    tags (keepTag k c.length u i) c 0 0 =
      (wave k u i ^ c.length) * coreAmp k c (rayB k u i) / k := by
  have he : keepTag k c.length u i = fun s j ↦
      (wave k u i ^ c.length / k) *
        cutTag (coreSheet k c.length (rayB k u i) 0) (coreH k) s j :=
    funext fun s ↦ funext fun j ↦ by rw [keepTag]; ring
  rw [he,tags_mul,coreAmp,amp_tags _ _ hv]
  ring


end
end Prism

