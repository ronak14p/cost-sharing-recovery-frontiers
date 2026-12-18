import CostSharingHierarchy.Dual
open Finset
noncomputable section
namespace Sharing
variable {ι E : Type} [Fintype ι] [DecidableEq ι] [Fintype E]
def unitAt (S : Finset ι) (i : ι) (T : Finset ι) (j : ι) : ℝ :=
  if S = T ∧ i = j then 1 else 0

theorem massExpansion (z : Finset ι → ℝ) (x : Share ι) :
    ∑ S, ∑ i ∈ S, x S i * mass z (unitAt S i) = mass z x := by
  unfold mass
  apply sum_congr rfl
  intro S _
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single S]
  · simp [unitAt,hi,mul_comm]
  · intro T _ ne
    simp [unitAt,Ne.symm ne]
  · simp

theorem chargeExpansion (a : E → Arc ι) (w : E → ℝ) (r : ℝ) (x : Share ι) :
    ∑ S, ∑ i ∈ S, x S i * charge a w r (unitAt S i) = charge a w r x := by
  have u (T : Finset ι) (j : ι) (hj : j ∈ T) :
      (∑ S, ∑ i ∈ S, x S i * unitAt S i T j) = x T j := by simp [unitAt,hj,ite_and]
  unfold charge
  simp only [mul_sum]
  conv_lhs =>
    arg 2
    ext S
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp only [mul_left_comm (x _ _) (w e),← mul_sum,mul_sub,sum_sub_distrib,
    mul_left_comm (x _ _) r]
  rw [u _ _ ((a e).inc (a e).mem),u _ _ (a e).mem]

theorem coordinateDual (a : E → Arc ι) (w : E → ℝ) (y z c : Finset ι → ℝ)
    (r b : ℝ) (hw : ∀ e, 0 ≤ w e) (hy : ∀ S, 0 ≤ y S) (hz : ∀ S, 0 ≤ z S)
    (bal : ∀ S, ∀ i ∈ S, mass z (unitAt S i) ≤
      mass y (unitAt S i) + charge a w r (unitAt S i))
    {x : Share ι} (hn : NN x) (hb : BB c b x) (hr : Relax r x) :
    b * ∑ S, z S * c S ≤ ∑ S, y S * c S := by
  refine chainDual a w y z c r b hw hy hz ?_ hn hb hr
  intro t ht
  rw [← massExpansion z t,← massExpansion y t,← chargeExpansion a w r t,← sum_add_distrib]
  apply sum_le_sum
  intro S _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (bal S i hi) (ht S i hi)
end Sharing
