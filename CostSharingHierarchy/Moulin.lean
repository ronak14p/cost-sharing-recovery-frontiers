import CostSharingHierarchy.Basic
open Finset
noncomputable section
namespace Sharing
variable {ι : Type} [DecidableEq ι] {x : Share ι} {v w : ι → ℝ}

def Fits (x : Share ι) (v : ι → ℝ) (S : Finset ι) := ∀ i ∈ S, x S i ≤ v i

def prune (x : Share ι) (v : ι → ℝ) (S : Finset ι) := S.filter fun i => x S i ≤ v i

def descend (x : Share ι) (v : ι → ℝ) (S : Finset ι) : Finset ι :=
  if _h : prune x v S = S then S else descend x v (prune x v S)
termination_by S.card
decreasing_by
  exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, _h⟩)

theorem greatest (hx : CM x) (S : Finset ι) :
    descend x v S ⊆ S ∧ Fits x v (descend x v S) ∧
    ∀ T ⊆ S, Fits x v T → T ⊆ descend x v S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [descend]
    split
    · rename_i h
      refine ⟨Subset.rfl, fun i hi => ?_, fun _ ht _ => ht⟩
      exact (mem_filter.mp (show i ∈ prune x v S by rwa [h])).2
    · rename_i h
      obtain ⟨hs,hf,hm⟩ := ih (prune x v S)
        (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,h⟩)
      exact ⟨hs.trans (filter_subset _ _), hf, fun T ht ft =>
        hm T (fun i hi => mem_filter.mpr ⟨ht hi, (hx ht i hi).trans (ft i hi)⟩) ft⟩

variable [Fintype ι]
def serve (x : Share ι) (v : ι → ℝ) := descend x v univ

theorem outcome (hx : CM x) (hn : NN x) {c : Finset ι → ℝ} {b : ℝ} (hb : BB c b x)
    (v : ι → ℝ) :
    (∀ i, 0 ≤ util x v (serve x v) i ∧ 0 ≤ pay x (serve x v) i) ∧
    b * c (serve x v) ≤ ∑ i, pay x (serve x v) i ∧
    ∑ i, pay x (serve x v) i ≤ c (serve x v) := by
  constructor
  · intro i
    by_cases h : i ∈ serve x v
    · exact ⟨by simp [util,h]; exact (greatest hx univ).2.1 i h,
        by simpa [pay,h] using hn _ i h⟩
    · simp [util,pay,h]
  · simpa [pay, ← sum_filter] using hb (serve x v)

theorem strongGSP (hx : CM x) (C : Finset ι) (agree : ∀ i ∉ C, w i = v i)
    (weak : ∀ i ∈ C, util x v (serve x v) i ≤ util x v (serve x w) i) :
    ∀ i ∈ C, util x v (serve x w) i ≤ util x v (serve x v) i := by
  have ft : Fits x v (serve x v) := (greatest hx univ).2.1
  have ir : ∀ i, 0 ≤ util x v (serve x v) i := by
    intro i
    unfold util
    split
    · exact sub_nonneg.mpr (ft i ‹_›)
    · exact le_rfl
  have sub : serve x w ⊆ serve x v := by
    apply (greatest hx univ).2.2 _ (subset_univ _)
    intro i hi
    by_cases hc : i ∈ C
    · simpa [util,hi] using (ir i).trans (weak i hc)
    · rw [← agree i hc]
      exact (greatest hx univ).2.1 i hi
  intro i _
  by_cases h : i ∈ serve x w
  · simp [util,h,sub h]; linarith [hx sub i h]
  · simpa only [util,if_neg h] using ir i
end Sharing
