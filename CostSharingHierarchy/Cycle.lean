import CostSharingHierarchy.Spike
open Finset
noncomputable section
namespace Sharing
abbrev V := Fin 4
def edgeCost (S : Finset V) : ℕ :=
  if S.card ≤ 1 then S.card else
  if S = {0,1} ∨ S = {1,2} ∨ S = {2,3} ∨ S = {0,3} then 1 else 2
def square (S : Finset V) : ℝ := edgeCost S
def share4 (r : ℝ) (S : Finset V) (_ : V) :=
  if S.card ≤ 2 ∧ edgeCost S = S.card then (1:ℝ)
  else if S.card = 3 then min (r/2) (2/3) else 1/2
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

theorem squareGame : Game square := by
  have m : ∀ S T : Finset V, S ⊆ T → edgeCost S ≤ edgeCost T := by decide
  exact ⟨by simp [square,edgeCost], fun S T h => Nat.cast_le.mpr (m S T h)⟩

theorem squareLower {r : ℝ} (hr : 1 ≤ r) :
    NN (share4 r) ∧ Relax r (share4 r) ∧ BB square (min 1 (3*r/4)) (share4 r) := by
  have h : 1/2 ≤ min (r/2) (2/3) := le_min (by linarith) (by norm_num)
  have k := min_le_left (r/2) (2/3)
  have g := min_le_right (r/2) (2/3)
  have lo : ∀ S i, 1/2 ≤ share4 r S i := by
    intro S i
    unfold share4
    split_ifs <;> linarith
  refine ⟨fun S i _ => le_trans (by norm_num) (lo S i),?_,?_⟩
  · intro S T st i hi
    have l := mul_le_mul_of_nonneg_left (lo S i) (by linarith : 0 ≤ r)
    unfold share4 at *
    split
    · rename_i ht
      have d : ∀ A B : Finset V, A ⊆ B → B.card ≤ 2 ∧ edgeCost B = B.card →
          A.card ≤ 2 ∧ edgeCost A = A.card := by decide
      rw [if_pos (d S T st ht)]
      linarith
    · split <;> linarith
  · intro S
    have types : ∀ A : Finset V, (A.card ≤ 2 ∧ edgeCost A = A.card) ∨
        (A.card = 2 ∧ edgeCost A = 1) ∨ (A.card = 3 ∧ edgeCost A = 2) ∨
        (A.card = 4 ∧ edgeCost A = 2) := by decide
    have u := min_le_left (1:ℝ) (3*r/4)
    have t := min_le_right (1:ℝ) (3*r/4)
    simp only [square,share4,sum_const,nsmul_eq_mul]
    rcases types S with q|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · rw [if_pos q,q.2,mul_one]
      exact ⟨mul_le_of_le_one_left (by positivity) u,le_rfl⟩
    · norm_num [a,b]
    · norm_num [a,b]
      rcases le_total (r/2) (2/3) with e|e
      · rw [min_eq_left e]; constructor <;> linarith
      · rw [min_eq_right e]; constructor <;> linarith
    · norm_num [a,b]

theorem squareUpper {x : Share V} {b r : ℝ} (hr : 1 ≤ r)
    (hb : BB square b x) (hx : Relax r x) : b ≤ min 1 (3*r/4) := by
  have cost01 : edgeCost {0,1} = 1 := by decide
  have h01 := hb {0,1}
  simp only [square,cost01,Nat.cast_one] at h01
  rw [sum_insert (by decide : (0:V) ∉ ({1} : Finset V))] at h01
  rw [sum_singleton] at h01
  have u01 := mul_le_mul_of_nonneg_left h01.2 (show 0 ≤ r by linarith only [hr])
  have cost12 : edgeCost {1,2} = 1 := by decide
  have h12 := hb {1,2}
  simp only [square,cost12,Nat.cast_one] at h12
  rw [sum_insert (by decide : (1:V) ∉ ({2} : Finset V))] at h12
  rw [sum_singleton] at h12
  have u12 := mul_le_mul_of_nonneg_left h12.2 (show 0 ≤ r by linarith only [hr])
  have cost23 : edgeCost {2,3} = 1 := by decide
  have h23 := hb {2,3}
  simp only [square,cost23,Nat.cast_one] at h23
  rw [sum_insert (by decide : (2:V) ∉ ({3} : Finset V))] at h23
  rw [sum_singleton] at h23
  have u23 := mul_le_mul_of_nonneg_left h23.2 (show 0 ≤ r by linarith only [hr])
  have cost03 : edgeCost {0,3} = 1 := by decide
  have h03 := hb {0,3}
  simp only [square,cost03,Nat.cast_one] at h03
  rw [sum_insert (by decide : (0:V) ∉ ({3} : Finset V))] at h03
  rw [sum_singleton] at h03
  have u03 := mul_le_mul_of_nonneg_left h03.2 (show 0 ≤ r by linarith only [hr])
  have cost012 : edgeCost {0,1,2} = 2 := by decide
  have h012 := hb {0,1,2}
  simp only [square,cost012,Nat.cast_ofNat] at h012
  rw [sum_insert (by decide : (0:V) ∉ ({1,2} : Finset V))] at h012
  rw [sum_insert (by decide : (1:V) ∉ ({2} : Finset V))] at h012
  rw [sum_singleton] at h012
  have cost013 : edgeCost {0,1,3} = 2 := by decide
  have h013 := hb {0,1,3}
  simp only [square,cost013,Nat.cast_ofNat] at h013
  rw [sum_insert (by decide : (0:V) ∉ ({1,3} : Finset V))] at h013
  rw [sum_insert (by decide : (1:V) ∉ ({3} : Finset V))] at h013
  rw [sum_singleton] at h013
  have cost023 : edgeCost {0,2,3} = 2 := by decide
  have h023 := hb {0,2,3}
  simp only [square,cost023,Nat.cast_ofNat] at h023
  rw [sum_insert (by decide : (0:V) ∉ ({2,3} : Finset V))] at h023
  rw [sum_insert (by decide : (2:V) ∉ ({3} : Finset V))] at h023
  rw [sum_singleton] at h023
  have cost123 : edgeCost {1,2,3} = 2 := by decide
  have h123 := hb {1,2,3}
  simp only [square,cost123,Nat.cast_ofNat] at h123
  rw [sum_insert (by decide : (1:V) ∉ ({2,3} : Finset V))] at h123
  rw [sum_insert (by decide : (2:V) ∉ ({3} : Finset V))] at h123
  rw [sum_singleton] at h123
  have a012010 := hx (show ({0,1} : Finset V) ⊆ {0,1,2} by decide) 0 (by decide)
  have a012011 := hx (show ({0,1} : Finset V) ⊆ {0,1,2} by decide) 1 (by decide)
  have a012121 := hx (show ({1,2} : Finset V) ⊆ {0,1,2} by decide) 1 (by decide)
  have a012122 := hx (show ({1,2} : Finset V) ⊆ {0,1,2} by decide) 2 (by decide)
  have a013010 := hx (show ({0,1} : Finset V) ⊆ {0,1,3} by decide) 0 (by decide)
  have a013011 := hx (show ({0,1} : Finset V) ⊆ {0,1,3} by decide) 1 (by decide)
  have a013030 := hx (show ({0,3} : Finset V) ⊆ {0,1,3} by decide) 0 (by decide)
  have a013033 := hx (show ({0,3} : Finset V) ⊆ {0,1,3} by decide) 3 (by decide)
  have a023232 := hx (show ({2,3} : Finset V) ⊆ {0,2,3} by decide) 2 (by decide)
  have a023233 := hx (show ({2,3} : Finset V) ⊆ {0,2,3} by decide) 3 (by decide)
  have a023030 := hx (show ({0,3} : Finset V) ⊆ {0,2,3} by decide) 0 (by decide)
  have a023033 := hx (show ({0,3} : Finset V) ⊆ {0,2,3} by decide) 3 (by decide)
  have a123121 := hx (show ({1,2} : Finset V) ⊆ {1,2,3} by decide) 1 (by decide)
  have a123122 := hx (show ({1,2} : Finset V) ⊆ {1,2,3} by decide) 2 (by decide)
  have a123232 := hx (show ({2,3} : Finset V) ⊆ {1,2,3} by decide) 2 (by decide)
  have a123233 := hx (show ({2,3} : Finset V) ⊆ {1,2,3} by decide) 3 (by decide)
  apply le_min
  · linarith only [h012.1,h012.2]
  · linarith
end Sharing
