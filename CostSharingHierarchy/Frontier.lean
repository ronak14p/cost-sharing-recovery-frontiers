import CostSharingHierarchy.Checks
open Finset
noncomputable section
namespace Sharing
variable {r p b t : ℝ}

def ranked (rank : P → ℕ) (q : Share P) (S : Finset P) (i : P) :=
  q (S.filter fun j => rank j < rank i) i

theorem sequentialUpper (rank : P → ℕ) (q : Share P) (hp : 2 ≤ p) (hr : 1 ≤ r)
    (hb : BB (spike special p) b (ranked rank q)) (hx : Relax r (ranked rank q)) :
    b ≤ min 1 ((1+r)/p) := by
  let x := ranked rank q
  have l := hb special
  have a := (hb {0}).2
  have d := (hb {1}).2
  have i := hx (show ({0}:Finset P) ⊆ special by decide) 0 (by decide)
  have j := hx (show ({1}:Finset P) ⊆ special by decide) 1 (by decide)
  norm_num [spike,special,Finset.ext_iff,Fin.forall_fin_succ] at l a d
  unfold special at i j
  have u := i.trans (mul_le_of_le_one_right (by linarith) a)
  have v := j.trans (mul_le_of_le_one_right (by linarith) d)
  apply le_min
  · nlinarith [l.1,l.2]
  rw [le_div_iff₀ (by linarith : 0 < p)]
  rcases le_total (rank 0) (rank 1) with h|h
  · have e : x {0,1} 0 = x {0} 0 := by
      simp [x,ranked,filter_insert,filter_singleton,not_lt.mpr h]
    change ranked rank q {0,1} 0 = _ at e
    unfold x at e
    linarith [l.1]
  · have e : x {0,1} 1 = x {1} 1 := by
      simp [x,ranked,filter_insert,filter_singleton,not_lt.mpr h]
    unfold x at e
    linarith [l.1]

def adjustments (t : ℝ) (i j : P) :=
  if i = 1 ∧ j = 0 then t-2 else (2-t)/2

def linearPrice (t : ℝ) := posted (affine (fun _ => 1) (adjustments t))

theorem linearRange (t : ℝ) :
    ∀ S i, linearPrice t S i =
      if i = 0 then 1 else if i = 1 then (if 0 ∈ S then t-1 else 1)
      else 1 + (if 0 ∈ S then (2-t)/2 else 0) + (if 1 ∈ S then (2-t)/2 else 0) := by
  intro S i
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases cases with rfl|rfl|rfl <;> rcases three S with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [linearPrice,posted,affine,past,sum_filter] <;>
    norm_num [adjustments] <;> linarith

theorem linearFeasible (ht : 2 ≤ t) (hu : t ≤ 3) (hr : 1 ≤ r) (tr : t ≤ 1+r) :
    NN (linearPrice t) ∧ Relax r (linearPrice t) := by
  have n : NN (linearPrice t) := by
    intro S i _
    rw [linearRange t]
    split_ifs <;> linarith
  refine ⟨n,?_⟩
  intro S T st i hi
  have a := le_mul_of_one_le_left (n S i hi) hr
  simp only [linearRange t] at a ⊢
  have s0 : 0 ∈ S → 0 ∈ T := fun h => st h
  have s1 : 1 ∈ S → 1 ∈ T := fun h => st h
  split_ifs at a ⊢ <;> first | linarith | exact absurd (s0 (by assumption)) (by assumption) | exact absurd (s1 (by assumption)) (by assumption)

theorem linearBudget (hp : 2 ≤ p) (ht : 2 ≤ t) (tp : t ≤ p)
    (ta : t ≤ p * (6/(p+4))) : BB (spike special p) (t/p) (linearPrice t) := by
  have pos : 0 < p := by linarith
  have u := (div_le_iff₀ pos).mpr (show t ≤ 1*p by linarith)
  have e := div_mul_cancel₀ t pos.ne'
  have f := div_mul_cancel₀ (6:ℝ) (show p+4 ≠ 0 by linarith)
  have v : t/p ≤ 6/(p+4) := (div_le_iff₀ pos).mpr (by linarith)
  intro S
  rcases three S with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [linearRange t,spike,special,Finset.ext_iff,Fin.forall_fin_succ] <;>
    (try constructor) <;> linarith

theorem affineFrontier (hp : 2 ≤ p) (hu : p ≤ 3) (hr : 1 ≤ r) :
    ∃ a d, NN (posted (affine a d)) ∧ Relax r (posted (affine a d)) ∧
      BB (spike special p) (min (6/(p+4)) ((1+r)/p)) (posted (affine a d)) := by
  let t := min (p*(6/(p+4))) (1+r)
  have pos : 0 < p := by linarith
  have hd : 0 < p+4 := by linarith
  have ht : 2 ≤ t := le_min (by
    rw [← mul_div_assoc,le_div_iff₀ hd]; linarith) (by linarith)
  have tp : t ≤ p := (min_le_left _ _).trans (mul_le_of_le_one_right pos.le
    ((div_le_iff₀ hd).mpr (by linarith)))
  have eq : t/p = min (6/(p+4)) ((1+r)/p) := by
    unfold t
    rw [← min_div_div_right pos.le,mul_div_cancel_left₀ _ pos.ne']
  obtain ⟨n,m⟩ := linearFeasible ht (tp.trans hu) hr (min_le_right _ _)
  rw [← eq]
  exact ⟨_,_,n,m,linearBudget hp ht tp (min_le_left _ _)⟩

def joint (t : ℝ) (S : Finset P) (i : P) :=
  if i = 1 ∧ 0 ∈ S then t-1 else if i = 2 ∧ 0 ∈ S ∧ 1 ∈ S then 3-t else 1

theorem jointPosted (t : ℝ) : posted (joint t) = joint t := by
  funext S i
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases cases with rfl|rfl|rfl <;> simp [posted,joint,past]

theorem sequentialFrontier (hp : 2 ≤ p) (hu : p ≤ 3) (hr : 1 ≤ r) :
    ∃ q, NN (posted q) ∧ Relax r (posted q) ∧
      BB (spike special p) (min 1 ((1+r)/p)) (posted q) := by
  let t := min p (1+r)
  have ht : 2 ≤ t := le_min hp (by linarith)
  have u : t ≤ p := min_le_left _ _
  have v : t ≤ 1+r := min_le_right _ _
  have pos : 0 < p := by linarith
  have eq : t/p = min 1 ((1+r)/p) := by
    unfold t
    rw [← min_div_div_right pos.le,div_self pos.ne']
  refine ⟨joint t,?_⟩
  rw [jointPosted,← eq]
  have n : NN (joint t) := by
    intro S i _
    unfold joint
    split_ifs <;> linarith
  refine ⟨n,?_,?_⟩
  · intro S T st i hi
    have a := le_mul_of_one_le_left (n S i hi) hr
    have g : i = 2 ∧ 0 ∈ S ∧ 1 ∈ S → i = 2 ∧ 0 ∈ T ∧ 1 ∈ T :=
      fun h => ⟨h.1,st h.2.1,st h.2.2⟩
    unfold joint at a ⊢
    split_ifs at a ⊢ <;> first | linarith |
      exact absurd (g (by assumption)) (by assumption) | simp_all
  · intro S
    have z : t/p ≤ 1 := (div_le_one pos).mpr u
    have e := div_mul_cancel₀ t pos.ne'
    rcases three S with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [joint,spike,special,Finset.ext_iff,Fin.forall_fin_succ] <;>
      (try constructor) <;> linarith

theorem affineCapUpper (rank : P → ℕ) (a : P → ℝ) (d : P → P → ℝ)
    (hp : 2 ≤ p) (hr : 1 ≤ r)
    (hb : BB (spike special p) b (ranked rank (fun A i => a i + ∑ j ∈ A, d i j)))
    (hx : Relax r (ranked rank (fun A i => a i + ∑ j ∈ A, d i j))) :
    b ≤ min (6/(p+4)) ((1+r)/p) :=
  le_min (orderBound hp rank a d hb)
    ((sequentialUpper rank _ hp hr hb hx).trans (min_le_right _ _))

theorem sequentialThreshold (hp : 2 ≤ p) (hu : p ≤ 3) (hr : 1 ≤ r) :
    (∃ q, NN (posted q) ∧ Relax r (posted q) ∧ BB (spike special p) 1 (posted q))
      ↔ p-1 ≤ r := by
  have pos : 0 < p := by linarith
  constructor
  · rintro ⟨q,_,hx,hb⟩
    have e : ranked Fin.val q = posted q := rfl
    rw [← e] at hx hb
    have u := (sequentialUpper Fin.val q hp hr hb hx).trans (min_le_right _ _)
    linarith [(le_div_iff₀ pos).mp u]
  · intro h
    obtain ⟨q,n,m,d⟩ := sequentialFrontier hp hu hr
    rw [min_eq_left ((le_div_iff₀ pos).mpr (by linarith) : 1 ≤ (1+r)/p)] at d
    exact ⟨q,n,m,d⟩

theorem zeroAttained (r : ℝ) :
    ∃ x, NN x ∧ Relax r x ∧ BB zeroGame 0 x := by
  refine ⟨fun _ _ => 0,fun _ _ _ => le_rfl,fun _ _ _ _ _ => by simp,?_⟩
  intro S
  simp [zeroGame]
  split <;> norm_num
end Sharing
