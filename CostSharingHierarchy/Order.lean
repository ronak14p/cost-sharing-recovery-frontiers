import CostSharingHierarchy.Basic
open Finset
noncomputable section
namespace Sharing
variable {ι : Type} [LinearOrder ι] {c : Finset ι → ℝ} {x : Share ι}
def past (S : Finset ι) (i : ι) := S.filter (· < i)
def marginal (c : Finset ι → ℝ) (S : Finset ι) (i : ι) :=
  c (insert i (past S i)) - c (past S i)
def DR (c : Finset ι → ℝ) := ∀ ⦃S T : Finset ι⦄, S ⊆ T → ∀ i ∉ T,
  c (insert i T) - c T ≤ c (insert i S) - c S

theorem marginalNN (hc : Game c) : NN (marginal c) :=
  fun _ _ _ => sub_nonneg.mpr (hc.2 (subset_insert _ _))

theorem marginalCM (hd : DR c) : CM (marginal c) :=
  fun _ _ h i _ => hd (filter_subset_filter _ h) i (by simp)

theorem marginalBB (hc : Game c) : BB c 1 (marginal c) := by
  intro S
  suffices (∑ i ∈ S, marginal c S i) = c S by simp [this]
  induction S using Finset.induction_on_max with
  | empty => simp [hc.1]
  | @insert a S h ih =>
    have ha : a ∉ S := fun ha => (lt_irrefl a) (h a ha)
    have p : past (insert a S) a = S := by
      simp [past,filter_insert,filter_true_of_mem h]
    rw [sum_insert ha,show marginal c (insert a S) a = c (insert a S) - c S by
      simp [marginal,p]]
    have e : (∑ i ∈ S, marginal c (insert a S) i) = ∑ i ∈ S, marginal c S i := by
      apply sum_congr rfl
      intro i hi
      simp [marginal,past,filter_insert,not_lt.mpr (h i hi).le]
    rw [e,ih,sub_add_cancel]

def Run (x : Share ι) (v : ι → ℝ) (U S : Finset ι) :=
  S ⊆ U ∧ ∀ i ∈ U, i ∈ S ↔ x (past S i) i ≤ v i

theorem runExists (x : Share ι) (v : ι → ℝ) (U : Finset ι) :
    ∃ S, Run x v U S := by
  induction U using Finset.induction_on_max with
  | empty => exact ⟨∅,by simp [Run]⟩
  | @insert a U h ih =>
    obtain ⟨S,hs,hr⟩ := ih
    have ha : a ∉ S := fun ha => (lt_irrefl a) (h a (hs ha))
    by_cases q : x (past S a) a ≤ v a
    · refine ⟨insert a S,insert_subset_insert a hs,?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · simpa [past,filter_insert] using q
      · simp [past,filter_insert,not_lt.mpr (h i hi).le,(h i hi).ne]
        exact hr i hi
    · refine ⟨S,hs.trans (subset_insert _ _),?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · simp [ha,q]
      · exact hr i hi

def posted (x : Share ι) (S : Finset ι) (i : ι) := x (past S i) i

theorem weakGSP {U S T C : Finset ι} {v w : ι → ℝ}
    (hs : Run x v U S) (ht : Run x w U T) (hc : C ⊆ U) (hne : C.Nonempty)
    (agree : ∀ i ∉ C, w i = v i) :
    ∃ i ∈ C, util (posted x) v T i
      ≤ util (posted x) v S i := by
  let a := C.min' hne
  have ha : a ∈ C := min'_mem _ _
  have e : past S a = past T a := by
    ext i
    simp only [past,mem_filter]
    by_cases hi : i < a
    · suffices ∀ j ∈ U, j < a → (j ∈ S ↔ j ∈ T) by
        by_cases h : i ∈ U
        · simp [this i h hi]
        · simp [show i ∉ S from mt (@hs.1 i) h,show i ∉ T from mt (@ht.1 i) h]
      intro j hj hja
      by_contra bad
      let D := U.filter fun k => ¬ (k ∈ S ↔ k ∈ T)
      have dn : D.Nonempty := ⟨j,mem_filter.mpr ⟨hj,bad⟩⟩
      let m := D.min' dn
      obtain ⟨hm,ne⟩ := mem_filter.mp (show m ∈ D from min'_mem _ _)
      have ml : m < a := lt_of_le_of_lt (min'_le D j (mem_filter.mpr ⟨hj,bad⟩)) hja
      have pm : past S m = past T m := by
        ext k
        simp only [past,mem_filter]
        by_cases l : k < m
        · have eq : k ∈ S ↔ k ∈ T := by
            by_contra nk
            have ku : k ∈ U := by
              by_contra kn
              exact nk (iff_of_false (mt (@hs.1 k) kn) (mt (@ht.1 k) kn))
            exact (not_le.mpr l) (min'_le D k (mem_filter.mpr ⟨ku,nk⟩))
          rw [eq]
        · simp [l]
      apply ne
      rw [hs.2 m hm,ht.2 m hm,pm,agree m (fun mc => (not_le.mpr ml) (min'_le C m mc))]
    · simp [hi]
  refine ⟨a,ha,?_⟩
  have f := hs.2 a (hc ha)
  unfold util posted
  rw [← e]
  by_cases k : a ∈ S
  · have l := f.mp k
    rw [if_pos k]
    split <;> linarith
  · have l := lt_of_not_ge (mt f.mpr k)
    rw [if_neg k]
    split <;> linarith

theorem unrestricted (hc : Game c) :
    NN (posted (marginal c)) ∧ BB c 1 (posted (marginal c)) := by
  have e : posted (marginal c) = marginal c := by
    funext S i
    simp [posted,marginal,past,filter_filter]
  rw [e]
  exact ⟨marginalNN hc,marginalBB hc⟩
end Sharing
