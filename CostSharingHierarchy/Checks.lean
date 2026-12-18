import CostSharingHierarchy.Cycle
import CostSharingHierarchy.Results
open Finset
noncomputable section
namespace Sharing
def links : Finset (Finset V) := {{0,1},{1,2},{2,3},{0,3}}
def covers (S : Finset V) (F : Finset (Finset V)) := S ⊆ F.biUnion id
instance (S : Finset V) (F : Finset (Finset V)) : Decidable (covers S F) := by
  unfold covers; infer_instance
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem edgeMinimum : ∀ S : Finset V,
    (∃ F : ↥links.powerset, covers S F ∧ F.val.card = edgeCost S) ∧
    ∀ F : ↥links.powerset, covers S F → edgeCost S ≤ F.val.card := by decide

theorem orderBound {p b : ℝ} (hp : 2 ≤ p) (rank : P → ℕ)
    (a : P → ℝ) (d : P → P → ℝ)
    (hb : BB (spike special p) b
      (fun S i => a i + ∑ j ∈ S.filter (fun j => rank j < rank i), d i j)) :
    b ≤ 6/(p+4) := by
  apply affineUpper hp hb
  refine ⟨a,fun i j => if rank j < rank i then d i j else 0,fun S => sum_congr rfl ?_⟩
  intro i _
  rw [sum_filter]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases h : j = i <;> simp [h]

theorem strictNumbers :
    (∃ x, NN x ∧ CM x ∧ BB (spike special 3) (2/3) x) ∧
    BB (spike special 3) (6/7) (offer 3) ∧ Core (spike special 3) (fun _ => 1) ∧
    (2:ℝ)/3 < 6/7 ∧ (6:ℝ)/7 < 1 := by
  obtain ⟨_,c,x,_,⟨_,a⟩,_⟩ := hierarchy (p := 3) (by norm_num) le_rfl
  exact ⟨x,by norm_num at a; exact a,c,by norm_num,by norm_num⟩

theorem submodularSmall {ι : Type} [LinearOrder ι] [Fintype ι]
    (h : Fintype.card ι ≤ 1) (c : Finset ι → ℝ) : DR c := by
  intro S T st i hi
  have u := card_le_univ (insert i T)
  rw [card_insert_of_notMem hi] at u
  have e : S = T := eq_of_subset_of_card_le st (by omega)
  rw [e]

theorem rootLift {ι : Type} [DecidableEq ι] {c : Finset ι → ℝ} {x : Share ι}
    (hn : NN x) (hm : CM x) (hb : BB c 1 x) :
    ∃ y : Share (Option ι), NN y ∧ CM y ∧ BB (fun S => c (S.eraseNone)) 1 y := by
  let y : Share (Option ι) := fun S i => i.elim 0 (x S.eraseNone)
  refine ⟨y,?_,?_,?_⟩
  · intro S i hi
    cases i with
    | none => exact le_rfl
    | some i => exact hn _ i (by simpa using hi)
  · intro S T st i hi
    cases i with
    | none => exact le_rfl
    | some i =>
      exact hm (S := S.eraseNone) (T := T.eraseNone) (by
        intro j hj; simpa using st (show some j ∈ S by simpa using hj)) i (by simpa using hi)
  · intro S
    have eq : ∑ i ∈ S, y S i = ∑ i ∈ S.eraseNone, x S.eraseNone i := by
      have e : ∑ i ∈ S.erase none, y S i = ∑ i ∈ S, y S i := by
        apply sum_subset (erase_subset _ _)
        intro i hi h
        have n : i = none := by by_contra hn'; exact h (mem_erase.mpr ⟨hn',hi⟩)
        subst i
        rfl
      rw [← e]
      symm
      apply sum_bij (fun i _ => some i)
      · intro i hi; simp_all only [mem_erase,mem_eraseNone,ne_eq,not_false_eq_true,
          reduceCtorEq,true_and]
      · intro i _ j _ eq; exact Option.some.inj eq
      · intro j hj
        cases j with
        | none => simp at hj
        | some j => exact ⟨j,by simpa using hj,rfl⟩
      · intro i _; rfl
    rw [eq]
    exact hb _

theorem rootedNotDR : ¬ DR rooted := by
  intro hd
  have h := hd (show ({1}:Finset P) ⊆ {1,2} by decide) 0 (by decide)
  norm_num [rooted,Finset.ext_iff,Fin.forall_fin_succ] at h

theorem squareThreshold {r : ℝ} (hr : 1 ≤ r) :
    (∃ x, NN x ∧ Relax r x ∧ BB square 1 x) ↔ 4/3 ≤ r := by
  constructor
  · rintro ⟨x,_,hx,hb⟩
    linarith [(squareUpper hr hb hx).trans (min_le_right _ _)]
  · intro h
    obtain ⟨n,m,b⟩ := squareLower hr
    rw [min_eq_left (by linarith : 1 ≤ 3*r/4)] at b
    exact ⟨_,n,m,b⟩

theorem spikeThreshold {r p : ℝ} (hr : 1 ≤ r) (hp : 2 ≤ p) :
    (∃ x, NN x ∧ Relax r x ∧ BB (spike special p) 1 x) ↔ p/2 ≤ r := by
  have ha : special.card = 2 := by decide
  have pos : 0 < p := by linarith
  constructor
  · rintro ⟨x,_,hx,hb⟩
    have u := (spikeUpper ha hp hr hb hx).trans (min_le_right _ _)
    linarith [(le_div_iff₀ pos).mp u]
  · intro h
    obtain ⟨n,m,b⟩ := spikeLower ha hp hr
    rw [min_eq_left ((le_div_iff₀ pos).mpr (by linarith) : 1 ≤ 2*r/p)] at b
    exact ⟨_,n,m,b⟩

def zeroGame (S : Finset (Fin 2)) : ℝ := if S.card = 2 then 1 else 0

theorem noFiniteRepair : Game zeroGame ∧ ∀ (r b : ℝ) (x : Share (Fin 2)),
    1 ≤ r → BB zeroGame b x → Relax r x → b ≤ 0 := by
  constructor
  · refine ⟨by simp [zeroGame],?_⟩
    intro S T st
    have l := card_le_card st
    have t := card_le_univ T
    simp at t
    unfold zeroGame
    split_ifs <;> first | norm_num1; done | omega
  intro r b x hr hb hx
  have l := (hb {0,1}).1
  have a := (hb {0}).2
  have d := (hb {1}).2
  norm_num [zeroGame] at a d l
  have u := hx (show ({0}:Finset (Fin 2)) ⊆ {0,1} by decide) 0 (by decide)
  have v := hx (show ({1}:Finset (Fin 2)) ⊆ {0,1} by decide) 1 (by decide)
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ r) a,
    mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ r) d]

-- Vertices 0,1,2 are nonroot players. Vertex 3 is the depot.
def reach (F : Finset (Finset V)) (i : P) : Prop :=
  if i = 0 then {0,3} ∈ F ∨ ({0,1} ∈ F ∧ {1,2} ∈ F ∧ {2,3} ∈ F)
  else if i = 1 then ({0,3} ∈ F ∧ {0,1} ∈ F) ∨ ({2,3} ∈ F ∧ {1,2} ∈ F)
  else {2,3} ∈ F ∨ ({0,3} ∈ F ∧ {0,1} ∈ F ∧ {1,2} ∈ F)

instance (F : Finset (Finset V)) (i : P) : Decidable (reach F i) := by
  unfold reach; infer_instance

theorem rootedMinimum (S : Finset P) :
    (∃ F : ↥links.powerset, (∀ i ∈ S, reach F i) ∧ (F.val.card : ℝ) = rooted S) ∧
    ∀ F : ↥links.powerset, (∀ i ∈ S, reach F i) → rooted S ≤ (F.val.card : ℝ) := by
  let f := fun T : Finset P => if T = {1} then 2 else T.card
  have h : ∀ T : Finset P,
      (∃ F : ↥links.powerset, (∀ i ∈ T, reach F i) ∧ F.val.card = f T) ∧
      ∀ F : ↥links.powerset, (∀ i ∈ T, reach F i) → f T ≤ F.val.card := by
    unfold f
    decide
  have e : rooted S = (f S : ℝ) := by simp [rooted,f]
  rw [e]
  obtain ⟨⟨F,hf,eq⟩,u⟩ := h S
  exact ⟨⟨F,hf,by rw [eq]⟩,fun G hg => Nat.cast_le.mpr (u G hg)⟩

theorem squareRootFour :
    ∃ y : Share (Option P), NN y ∧ CM y ∧ BB (fun S => rooted S.eraseNone) 1 y :=
  rootLift rootedExact.2.1 rootedExact.2.2.1 rootedExact.2.2.2
end Sharing
