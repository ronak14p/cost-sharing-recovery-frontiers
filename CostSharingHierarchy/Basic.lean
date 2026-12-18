import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
open Finset
noncomputable section
namespace Sharing
variable {ι : Type} [DecidableEq ι]
abbrev Share (ι : Type) := Finset ι → ι → ℝ
def CM (x : Share ι) : Prop := ∀ ⦃S T : Finset ι⦄, S ⊆ T → ∀ i ∈ S, x T i ≤ x S i
def Relax (r : ℝ) (x : Share ι) : Prop := ∀ ⦃S T : Finset ι⦄, S ⊆ T → ∀ i ∈ S, x T i ≤ r * x S i
def BB (c : Finset ι → ℝ) (b : ℝ) (x : Share ι) : Prop :=
  ∀ S, b * c S ≤ ∑ i ∈ S, x S i ∧ ∑ i ∈ S, x S i ≤ c S
def NN (x : Share ι) : Prop := ∀ S, ∀ i ∈ S, 0 ≤ x S i
def pay (x : Share ι) (S : Finset ι) (i : ι) := if i ∈ S then x S i else 0
def util (x : Share ι) (v : ι → ℝ) (S : Finset ι) (i : ι) :=
  if i ∈ S then v i - x S i else 0
def Game (c : Finset ι → ℝ) : Prop := c ∅ = 0 ∧ Monotone c
end Sharing
