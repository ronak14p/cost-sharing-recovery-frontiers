import CostSharingHierarchy.Spike
open Finset
noncomputable section
namespace Sharing
variable {ι : Type} [LinearOrder ι] {c : Finset ι → ℝ}

theorem submodularExact (hc : Game c) (hd : DR c) :
    ∃ x, NN x ∧ CM x ∧ BB c 1 x :=
  ⟨marginal c,marginalNN hc,marginalCM hd,marginalBB hc⟩

variable {E : Type} [Fintype E]
def paths (w : E → ℝ) (D : E → Finset ι) (S : Finset ι) : ℝ :=
  ∑ e, if Disjoint S (D e) then 0 else w e

theorem treeExact (w : E → ℝ) (D : E → Finset ι) (hw : ∀ e, 0 ≤ w e) :
    Game (paths w D) ∧ ∃ x, NN x ∧ CM x ∧ BB (paths w D) 1 x := by
  have hc : Game (paths w D) := by
    refine ⟨by simp [paths],?_⟩
    intro S T st
    apply sum_le_sum
    intro e _
    by_cases ht : Disjoint T (D e)
    · simp [ht,ht.mono_left st]
    · simp [ht]; split <;> simp [hw e]
  refine ⟨hc,submodularExact hc ?_⟩
  intro S T st i _
  unfold paths
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro e _
  by_cases ht : Disjoint T (D e)
  · simp [disjoint_insert_left,ht,ht.mono_left st]
  · by_cases h : Disjoint S (D e) <;>
      simp [disjoint_insert_left,ht,h]; split <;> simp [hw e]

def rooted (S : Finset P) : ℝ := if S = {1} then 2 else S.card
def rootPrice (S : Finset P) (_ : P) : ℝ := if S = {1} then 2 else 1

theorem rootedExact : Game rooted ∧ NN rootPrice ∧ CM rootPrice ∧ BB rooted 1 rootPrice := by
  refine ⟨⟨by simp [rooted],?_⟩,?_,?_,?_⟩
  · intro S T st
    by_cases h : S = T
    · rw [h]
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨st,h⟩)
    unfold rooted
    split_ifs with a b b
    · exact le_rfl
    · rw [a,card_singleton] at lt
      exact_mod_cast (show 2 ≤ T.card by omega)
    · rw [b,card_singleton] at lt
      exact_mod_cast (show S.card ≤ 2 by omega)
    · exact_mod_cast lt.le
  · intro S i _
    unfold rootPrice
    split <;> norm_num
  · intro S T st i hi
    by_cases t : T = {1}
    · have s : S = {1} := by
        subst T
        exact (eq_of_subset_of_card_le st (by simpa using card_pos.mpr ⟨i,hi⟩))
      simp [rootPrice,s,t]
    · unfold rootPrice
      split_ifs <;> first | contradiction | norm_num
  · intro S
    by_cases h : S = {1}
    · subst S; simp [rootPrice,rooted]
    · simp [rootPrice,rooted,h]

def Core [Fintype ι] (c : Finset ι → ℝ) (a : ι → ℝ) :=
  (∀ i, 0 ≤ a i) ∧ (∀ S, ∑ i ∈ S, a i ≤ c S) ∧ ∑ i, a i = c univ

theorem spikeCore {p : ℝ} (hp : 2 ≤ p) :
    Core (spike special p) (fun _ => 1) := by
  refine ⟨fun _ => by norm_num,?_,?_⟩
  · intro S
    by_cases h : S = special
    · subst S; simpa [spike,show special.card = 2 by decide] using hp
    · simp [spike,h]
  · simp [spike,show (univ : Finset P) ≠ special by decide]

theorem hierarchy {p : ℝ} (hp : 2 < p) (hq : p ≤ 3) :
    Game (spike special p) ∧ Core (spike special p) (fun _ => 1) ∧
    (∃ x, NN x ∧ CM x ∧ BB (spike special p) (2/p) x) ∧
    (∀ b x, BB (spike special p) b x → CM x → b ≤ 2/p) ∧
    (NN (offer p) ∧ BB (spike special p) (6/(p+4)) (offer p)) ∧
    (∀ b a d, BB (spike special p) b (posted (affine a d)) → b ≤ 6/(p+4)) ∧
    2/p < 6/(p+4) ∧ 6/(p+4) < 1 := by
  have ha : special.card = 2 := by decide
  have lt : 2/p < 1 := (div_lt_one (by linarith : 0 < p)).mpr hp
  obtain ⟨n,m,b⟩ := spikeLower ha hp.le (le_refl 1)
  rw [mul_one,min_eq_right lt.le] at b
  refine ⟨spikeGame ha hp.le hq,spikeCore hp.le,⟨_,n,?_,b⟩,?_,affineLower hp.le hq,
    fun _ a d hb => affineUpper hp.le hb (postedPairwise a d),?_,?_⟩
  · simpa [CM,Relax] using m
  · intro b x hb hx
    have u := spikeUpper ha hp.le (le_refl 1) hb (by simpa [Relax,CM] using hx)
    simpa using (u.trans (min_le_right _ _))
  · exact (div_lt_div_iff₀ (by linarith : 0 < p) (by linarith : 0 < p+4)).mpr (by linarith)
  · exact (div_lt_one (by linarith : 0 < p+4)).mpr (by linarith)

theorem smallExact [Fintype ι] (h : Fintype.card ι ≤ 2) (hc : Game c) :
    ∃ a : ι → ℝ, ∃ d : ι → ι → ℝ, ∃ x : Share ι,
      (∀ S i, x S i = a i + ∑ j ∈ S, d i j) ∧ NN (posted x) ∧ BB c 1 (posted x) := by
  let a := fun i => marginal c ∅ i
  let d := fun i j => marginal c {j} i - a i
  let x : Share ι := fun S i => a i + ∑ j ∈ S, d i j
  have eq : posted x = posted (marginal c) := by
    funext S i
    unfold posted
    have hle : (past S i).card ≤ 1 := by
      have u := card_le_univ (insert i (past S i))
      rw [card_insert_of_notMem (by simp [past])] at u
      omega
    rcases Nat.eq_zero_or_pos (past S i).card with z|z
    · rw [card_eq_zero.mp z]; simp [x,a]
    · obtain ⟨j,hj⟩ := card_eq_one.mp (show (past S i).card = 1 by omega)
      rw [hj]
      simp [x,d]
  refine ⟨a,d,x,fun _ _ => rfl,?_⟩
  rw [eq]
  exact unrestricted hc

theorem twoPlayerGap :
    Game (ramp (ι := Fin 2) 2) ∧ ¬ DR (ramp (ι := Fin 2) 2) ∧
    ∀ b x, BB (ramp (ι := Fin 2) 2) b x → CM x → b ≤ 1/2 := by
  refine ⟨rampGame _,?_,?_⟩
  · intro hd
    have h := hd (empty_subset ({0} : Finset (Fin 2))) 1 (by decide)
    norm_num [ramp] at h
  · intro b x hb hx
    have u := rampUpper (k := 2) (m := 2) (by decide) univ (by decide) (le_refl 1) hb
      (fun _ _ st _ i hi => by simpa using hx st i hi)
    norm_num at u
    exact u
end Sharing
