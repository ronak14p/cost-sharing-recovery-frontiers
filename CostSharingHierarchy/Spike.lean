import CostSharingHierarchy.Order
import CostSharingHierarchy.Dual
open Finset
noncomputable section
namespace Sharing
variable {ι : Type} [DecidableEq ι]
def spike (A : Finset ι) (p : ℝ) (S : Finset ι) : ℝ :=
  if S = A then p else S.card

def raised (A : Finset ι) (p r : ℝ) (S : Finset ι) (_ : ι) : ℝ :=
  if S = A then min r (p/2) else 1

variable {A : Finset ι} {p r b : ℝ}
theorem spikeGame (ha : A.card = 2) (hp : 2 ≤ p) (hq : p ≤ 3) :
    Game (spike A p) := by
  constructor
  · have e : ∅ ≠ A := by rintro rfl; simp at ha
    simp [spike,e]
  intro S T st
  by_cases eq : S = T
  · exact le_of_eq (congrArg _ eq)
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨st,eq⟩)
  simp only [spike]
  split_ifs with s t t
  · exact (eq (s.trans t.symm)).elim
  · have h : (3:ℝ) ≤ T.card := by exact_mod_cast (show 3 ≤ T.card by rw [s,ha] at lt; omega)
    exact hq.trans h
  · have h : (S.card:ℝ) ≤ 2 := by exact_mod_cast (show S.card ≤ 2 by rw [t,ha] at lt; omega)
    exact h.trans hp
  · exact_mod_cast lt.le

theorem spikeLower (ha : A.card = 2) (hp : 2 ≤ p) (hr : 1 ≤ r) :
    NN (raised A p r) ∧ Relax r (raised A p r) ∧
    BB (spike A p) (min 1 (2*r/p)) (raised A p r) := by
  have l : 1 ≤ min r (p/2) := le_min hr (by linarith)
  have u := min_le_left r (p/2)
  have t := min_le_right r (p/2)
  refine ⟨?_,?_,?_⟩
  · intro S i _
    unfold raised
    split <;> linarith
  · intro S T _ i _
    have h : 1 ≤ raised A p r S i := by unfold raised; split <;> linarith
    apply le_trans _ (le_mul_of_one_le_right (by linarith : 0 ≤ r) h)
    unfold raised
    split <;> linarith
  · intro S
    simp only [raised,spike,sum_const,nsmul_eq_mul]
    have h := min_le_left (1:ℝ) (2*r/p)
    split
    · subst S
      rw [ha,Nat.cast_ofNat]
      have g := (le_div_iff₀ (by linarith : 0 < p)).mp (min_le_right 1 (2*r/p))
      have d := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ p)
      rw [show 2 * min r (p/2) = min (2*r) p by
        rcases le_total r (p/2) with q|q
        · rw [min_eq_left q,min_eq_left (by linarith : 2*r ≤ p)]
        · rw [min_eq_right q,min_eq_right (by linarith : p ≤ 2*r)]; linarith]
      exact ⟨le_min g (by linarith),min_le_right _ _⟩
    · simp only [mul_one,le_refl,and_true]
      exact mul_le_of_le_one_left (by positivity) h

theorem spikeUpper (ha : A.card = 2) (hp : 2 ≤ p) (hr : 1 ≤ r)
    {x : Share ι} (hb : BB (spike A p) b x) (hx : Relax r x) :
    b ≤ min 1 (2*r/p) := by
  obtain ⟨l,u⟩ := hb A
  simp [spike] at l u
  have s : (∑ i ∈ A, x A i) ≤ ∑ _i ∈ A, r := by
    apply sum_le_sum
    intro i hi
    have ne : ({i} : Finset ι) ≠ A := by rintro rfl; simp at ha
    have ub := (hb {i}).2
    simp [spike,ne] at ub
    exact (hx (singleton_subset_iff.mpr hi) i (by simp)).trans
      (mul_le_of_le_one_right (by linarith) ub)
  simp [ha] at s
  exact le_min (by nlinarith) ((le_div_iff₀ (by linarith : 0 < p)).mpr (by linarith))

abbrev P := Fin 3
@[simp] theorem n02 : (0:P) ≠ 2 := by decide
@[simp] theorem n20 : (2:P) ≠ 0 := by decide
@[simp] theorem n12 : (1:P) ≠ 2 := by decide
@[simp] theorem n21 : (2:P) ≠ 1 := by decide
@[simp] theorem l01 : (0:P) < 1 := by decide
@[simp] theorem l02 : (0:P) < 2 := by decide
@[simp] theorem l12 : (1:P) < 2 := by decide
@[simp] theorem l21 : ¬(2:P) < 1 := by decide
def special : Finset P := {0,1}
theorem three (S : Finset P) : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨
    S = {0,1} ∨ S = {0,2} ∨ S = {1,2} ∨ S = {0,1,2} := by
  revert S
  decide

def affine (a : P → ℝ) (d : P → P → ℝ) (S : Finset P) (i : P) :=
  a i + ∑ j ∈ S, d i j
def delta (p : ℝ) (i j : P) := (if i = 1 ∧ j = 0 then p else 2) * (6/(p+4)) - 2
def offer (p : ℝ) := posted (affine (fun _ => 1) (delta p))

theorem affineUpper {x : Share P} (hp : 2 ≤ p) (hb : BB (spike special p) b x)
    (pairwise : ∃ (a : P → ℝ) (d : P → P → ℝ), ∀ S, (∑ i ∈ S, x S i) =
      ∑ i ∈ S, (a i + ∑ j ∈ S, if j = i then 0 else d i j)) :
    b ≤ 6/(p+4) := by
  obtain ⟨a,d,h⟩ := pairwise
  have f := (hb {0,1,2}).2
  have g := (hb {0,1}).1
  have k := (hb {0,2}).1
  have m := (hb {1,2}).1
  have u := (hb {0}).2
  have v := (hb {1}).2
  have w := (hb {2}).2
  simp only [h] at f g k m u v w
  norm_num [spike,special,Finset.ext_iff,Fin.forall_fin_succ] at f g k m u v w
  apply (le_div_iff₀ (by linarith : 0 < p+4)).mpr
  linarith

theorem postedPairwise (a : P → ℝ) (d : P → P → ℝ) :
    ∃ (u : P → ℝ) (v : P → P → ℝ), ∀ S, (∑ i ∈ S, posted (affine a d) S i) =
      ∑ i ∈ S, (u i + ∑ j ∈ S, if j = i then 0 else v i j) := by
  refine ⟨a,fun i j => if j < i then d i j else 0,fun S => sum_congr rfl ?_⟩
  intro i _
  unfold posted affine past
  rw [sum_filter]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases h : j = i <;> simp [h]

theorem affineLower (hp : 2 ≤ p) (hq : p ≤ 3) :
    NN (offer p) ∧ BB (spike special p) (6/(p+4)) (offer p) := by
  have eq : 6/(p+4) * (p+4) = 6 := div_mul_cancel₀ _ (by linarith)
  have h : 6/7 ≤ 6/(p+4) := (le_div_iff₀ (by linarith : 0 < p+4)).mpr (by linarith)
  have t : 6/(p+4) ≤ 1 := (div_le_iff₀ (by linarith : 0 < p+4)).mpr (by linarith)
  constructor
  · intro S i hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by clear hi; revert i; decide
    rcases cases with rfl|rfl|rfl <;> rcases three S with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [offer,posted,affine,past,sum_filter] <;> norm_num [delta] <;> nlinarith
  · intro S
    rcases three S with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [offer,posted,affine,past,sum_filter] <;> norm_num [delta,spike,special,Finset.ext_iff,Fin.forall_fin_succ] <;>
      (try constructor) <;> nlinarith
end Sharing
