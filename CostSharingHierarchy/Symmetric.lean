import CostSharingHierarchy.Dual
open Finset
noncomputable section
namespace Sharing
variable {ι : Type} [DecidableEq ι]
def radial (f : ℕ → ℝ) (T : Finset ι) := T.card * f T.card

theorem averageBound (v : ι → ℝ) (a : ℝ) (k : ℕ) (hk : 0 < k)
    (T : Finset ι) (kt : k ≤ T.card)
    (h : ∀ S ⊆ T, S.card = k → (∑ i ∈ S, v i) ≤ S.card * a) :
    (∑ i ∈ T, v i) ≤ T.card * a := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases e : T.card = k
    · exact h T Subset.rfl e
    obtain ⟨j,hj,l⟩ := exists_min_image T v (card_pos.mp (by omega))
    have sz := card_erase_of_mem hj
    have d := ih (T.erase j) (erase_ssubset hj) (by omega)
      (fun S st => h S (st.trans (erase_subset _ _)))
    have p : 0 < ((T.erase j).card : ℝ) := by
      exact_mod_cast (show 0 < (T.erase j).card by omega)
    have q : ((T.erase j).card : ℝ) * v j ≤ ∑ i ∈ T.erase j, v i := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun i hi => l i (mem_of_mem_erase hi)
    have u := le_of_mul_le_mul_left (q.trans d) p
    have y : ((T.erase j).card : ℝ) + 1 = T.card := by
      exact_mod_cast (show (T.erase j).card + 1 = T.card by omega)
    rw [← add_sum_erase _ v hj,← y]
    linarith

theorem radialUpper {x : Share ι} {b r : ℝ} {f : ℕ → ℝ} (hr : 1 ≤ r)
    (hb : BB (radial f) b x) (hx : Relax r x) (T : Finset ι)
    (k : ℕ) (hk : 0 < k) (kt : k ≤ T.card) :
    b * f T.card ≤ r * f k := by
  have d : 0 < (T.card : ℝ) := by exact_mod_cast hk.trans_le kt
  apply le_of_mul_le_mul_left _ d
  rw [mul_left_comm]
  apply (hb T).1.trans
  apply averageBound (x T) _ k hk T kt
  intro S st sk
  calc
    _ ≤ ∑ i ∈ S, r * x S i := sum_le_sum (hx st)
    _ = r * ∑ i ∈ S, x S i := (mul_sum _ _ _).symm
    _ ≤ r * radial f S := mul_le_mul_of_nonneg_left (hb S).2 (by linarith)
    _ = _ := by unfold radial; rw [sk,mul_left_comm]

omit [DecidableEq ι] in
theorem radialLower {f : ℕ → ℝ} {b r : ℝ} (hr : 1 ≤ r) (hb : b ≤ 1)
    (hf : ∀ k, 0 ≤ f k)
    (h : ∀ T : Finset ι, ∀ k, 0 < k → k ≤ T.card → b * f T.card ≤ r * f k) :
    ∃ x : Share ι, NN x ∧ Relax r x ∧ BB (radial f) b x := by
  have aux : ∀ T : Finset ι, ∃ k, T.Nonempty → 0 < k ∧ k ≤ T.card ∧
      ∀ j, 0 < j → j ≤ T.card → f k ≤ f j := by
    intro T
    by_cases ht : T.Nonempty
    · let I := (range (T.card+1)).erase 0
      have w : ∀ i, i ∈ I ↔ 0 < i ∧ i ≤ T.card := by
        intro i; simp [I]; omega
      obtain ⟨k,hk,l⟩ := exists_min_image I f ⟨T.card,(w _).mpr ⟨card_pos.mpr ht,le_rfl⟩⟩
      exact ⟨k,fun _ => ⟨((w _).mp hk).1,((w _).mp hk).2,
        fun j hj jt => l j ((w _).mpr ⟨hj,jt⟩)⟩⟩
    · exact ⟨0,fun e => (ht e).elim⟩
  choose k hk using aux
  refine ⟨fun T _ => min (f T.card) (r * f (k T)),?_,?_,?_⟩
  · intro T i _
    exact le_min (hf _) (mul_nonneg (by linarith) (hf _))
  · intro S T st i hi
    obtain ⟨a,d,l⟩ := hk S ⟨i,hi⟩
    have t := (hk T ⟨i,st hi⟩).2.2 _ a (d.trans (card_le_card st))
    have u := l S.card (card_pos.mpr ⟨i,hi⟩) le_rfl
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
      (t.trans (le_min u (le_mul_of_one_le_left (hf _) hr))) (by linarith))
  · intro T
    simp only [sum_const,nsmul_eq_mul,radial]
    by_cases ht : T.Nonempty
    · rw [mul_left_comm]
      have d := hk T ht
      exact ⟨mul_le_mul_of_nonneg_left (le_min (mul_le_of_le_one_left (hf _) hb)
        (h T _ d.1 d.2.1)) (by positivity),
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)⟩
    · simp [not_nonempty_iff_eq_empty.mp ht]
end Sharing
