import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedCharts
open MvPowerSeries

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TateAlgebraGroebner

def descent {α : Type*} [LT α] (S' S : Finset α) : Prop :=
  ∃ a ∈ S, ∀ b ∈ S', (b ∈ S ∧ b ≠ a) ∨ b < a

lemma descending_wellFounded {α : Type*} [LinearOrder α] [WellFoundedLT α] :
    WellFounded (descent (α := α)) := by
  classical
  refine Subrelation.wf ?_
    (InvImage.wf (fun S : Finset α => S.val) Multiset.wellFounded_isDershowitzMannaLT)
  intro S' S ⟨a, ha, h⟩
  have haS' : a ∉ S' := fun haS' => by
    rcases h a haS' with h1 | h1
    · exact h1.2 rfl
    · exact lt_irrefl _ h1
  refine ⟨S'.val.filter (· ∈ S), S'.val.filter (· ∉ S), S.val.filter (· ∉ S'), ?_, ?_, ?_, ?_⟩
  · intro hZ
    have : a ∈ S.val.filter (· ∉ S') := by
      rw [Multiset.mem_filter]; exact ⟨ha, haS'⟩
    rw [hZ] at this; simp at this
  · exact (Multiset.filter_add_not _ _).symm
  · show S.val = _
    conv_lhs => rw [← Multiset.filter_add_not (· ∈ S') S.val]
    congr 1
    apply (Multiset.Nodup.ext (Multiset.Nodup.filter _ S.nodup)
      (Multiset.Nodup.filter _ S'.nodup)).2
    intro b; simp only [Multiset.mem_filter, Finset.mem_val]; tauto
  · intro y hy
    rw [Multiset.mem_filter] at hy
    refine ⟨a, ?_, ?_⟩
    · rw [Multiset.mem_filter]; exact ⟨ha, haS'⟩
    · rcases h y hy.1 with h1 | h1
      · exact absurd h1.1 hy.2
      · exact h1

lemma norm_tsum_le_of_ultrametric {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E] {f : ℕ → E}
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ n, ‖f n‖ ≤ B) : ‖∑' n, f n‖ ≤ B := by
  by_cases hs : Summable f
  · refine le_of_tendsto' (hs.hasSum.tendsto_sum_nat.norm) fun S => ?_
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun i _ => hf i
  · rw [tsum_eq_zero_of_not_summable hs]; simpa using hB

abbrev Index (r s : ℕ) := Lex ((MonomialOrder.degLex (σ := Fin r)).syn × Fin s)

noncomputable def index {r s : ℕ} (π : Fin s × (Fin r →₀ ℕ)) : Index r s :=
  toLex ((MonomialOrder.degLex (σ := Fin r)).toSyn π.2, π.1)

lemma leadingKey_injective {r s : ℕ} : Function.Injective (index (r := r) (s := s)) := by
  intro π π' h
  simp only [index, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
  exact Prod.ext h.2 h.1

lemma leadingKey_shift_lt {r s : ℕ} (i j : Fin s) (μ μ' ν : Fin r →₀ ℕ) :
    index (i, μ + ν) < index (j, μ' + ν) ↔ index (i, μ) < index (j, μ') := by
  simp only [index, Prod.Lex.lt_iff, ofLex_toLex, map_add, add_lt_add_iff_right, add_left_inj]

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TateAlgebraGroebner
