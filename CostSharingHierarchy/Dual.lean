import Mathlib.Algebra.BigOperators.Ring.Finset
import CostSharingHierarchy.Basic
open Finset
noncomputable section
namespace Sharing
variable {ι : Type} [Fintype ι]
structure Arc (ι : Type) where
  lo : Finset ι
  hi : Finset ι
  i : ι
  inc : lo ⊆ hi
  mem : i ∈ lo

def mass (f : Finset ι → ℝ) (x : Share ι) :=
  ∑ S, f S * ∑ i ∈ S, x S i

def charge {E : Type} [Fintype E] (a : E → Arc ι) (w : E → ℝ)
    (r : ℝ) (x : Share ι) :=
  ∑ e, w e * (x (a e).hi (a e).i - r * x (a e).lo (a e).i)

theorem chainDual {E : Type} [Fintype E] (a : E → Arc ι) (w : E → ℝ)
    (y z c : Finset ι → ℝ) (r b : ℝ)
    (hw : ∀ e, 0 ≤ w e) (hy : ∀ S, 0 ≤ y S) (hz : ∀ S, 0 ≤ z S)
    (bal : ∀ x : Share ι, NN x → mass z x ≤ mass y x + charge a w r x)
    {x : Share ι} (hn : NN x) (hb : BB c b x) (hr : Relax r x) :
    b * ∑ S, z S * c S ≤ ∑ S, y S * c S := by
  have non : charge a w r x ≤ 0 := by
    apply sum_nonpos
    intro e _
    exact mul_nonpos_of_nonneg_of_nonpos (hw e)
      (sub_nonpos.mpr (hr (a e).inc _ (a e).mem))
  calc
    _ ≤ mass z x := by
      unfold mass
      rw [mul_sum]
      apply sum_le_sum
      intro S _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hb S).1 (hz S)
    _ ≤ mass y x + charge a w r x := bal x hn
    _ ≤ mass y x := by linarith
    _ ≤ _ := sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hb S).2 (hy S)

omit [Fintype ι]
section
def cap (k : ℕ) (r : ℝ) (x : Share ι) :=
  ∀ ⦃S T : Finset ι⦄, S ⊆ T → T.card ≤ k → ∀ i ∈ S, x T i ≤ r * x S i

def ramp (k : ℕ) (S : Finset ι) : ℝ :=
  if S.card < k then S.card else 2 * (S.card : ℝ)
def rates (k m : ℕ) (r : ℝ) (S : Finset ι) (_ : ι) : ℝ :=
  if S.card < k then 1 else if S.card ≤ m then min r 2 else 2

theorem rampGame (k : ℕ) : Game (ramp (ι := ι) k) := by
  constructor
  · simp [ramp]
  · intro S T st
    have h : S.card ≤ T.card := card_le_card st
    have hh : (S.card : ℝ) ≤ T.card := by exact_mod_cast h
    unfold ramp
    split_ifs <;> first | omega | linarith [Nat.cast_nonneg (α := ℝ) S.card]

theorem rampLower (k m : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    NN (rates (ι := ι) k m r) ∧ cap m r (rates (ι := ι) k m r) ∧
    BB (ramp (ι := ι) k) (if k ≤ m then min r 2 / 2 else 1) (rates k m r) := by
  have h : 1 ≤ min r 2 := le_min hr (by norm_num)
  have t := min_le_right r (2 : ℝ)
  have l := min_le_left r (2 : ℝ)
  constructor
  · intro S i _
    unfold rates
    split_ifs <;> linarith
  constructor
  · intro S T st ht i _
    have h1 : 1 ≤ rates k m r S i := by unfold rates; split_ifs <;> linarith
    apply le_trans _ (le_mul_of_one_le_right (by linarith : 0 ≤ r) h1)
    unfold rates
    rw [if_pos ht] -- inner
    split <;> linarith
  · intro S
    simp only [rates,ramp,sum_const,nsmul_eq_mul]
    have p := Nat.cast_nonneg (α := ℝ) S.card
    have q := mul_le_mul_of_nonneg_left t p
    split_ifs <;> first | omega | constructor <;> linarith

theorem rampUpper {k m : ℕ} {r b : ℝ} {x : Share ι} (hk : 2 ≤ k)
    (w : Finset ι) (hw : w.card = k) (hr : 1 ≤ r)
    (hb : BB (ramp k) b x) (h : cap m r x) :
    b ≤ if k ≤ m then min r 2 / 2 else 1 := by
  have pos : 0 < (w.card : ℝ) := by exact_mod_cast (show 0 < w.card by omega)
  obtain ⟨lo,hi⟩ := hb w
  rw [ramp,if_neg (by omega)] at lo hi
  have one : b ≤ 1 := by nlinarith
  split
  · rename_i km
    have ub : (∑ i ∈ w, x w i) ≤ w.card * r := by
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro i hi'
      have s := (hb {i}).2
      simp [ramp,show 1 < k by omega] at s
      exact (h (singleton_subset_iff.mpr hi') (by omega) i (by simp)).trans
        (mul_le_of_le_one_right (by linarith) s)
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),le_min_iff]
    constructor <;> nlinarith
  · exact one
end
end Sharing
