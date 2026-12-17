import Desingularization.SemistableReduction.EquivariantFamilies.AlgebraicIsometricExtension
open Polynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.HahnSeriesEmbedding
universe u

section
variable {k S F : Type u} [Field k] [NormedField S] [NormedField F] [Algebra k S] [Algebra k F]

def isometricLiftsLE (K₀ : IntermediateField k S) : Set (Lifts k S F) :=
  {m | m.carrier ≤ K₀ ∧ ∀ z, ‖m.emb z‖ = ‖(z : S)‖}

theorem bot_mem_isometricLiftsLE (K₀ : IntermediateField k S) (hS : ∀ c : k, c ≠ 0 → ‖algebraMap k S c‖ = 1)
    (hF : ∀ c : k, c ≠ 0 → ‖algebraMap k F c‖ = 1) : (⊥ : Lifts k S F) ∈ isometricLiftsLE K₀ := by
  refine ⟨bot_le, fun z => ?_⟩
  obtain ⟨c, rfl⟩ := (botEquiv k S).symm.surjective z
  have e1 : (⊥ : Lifts k S F).emb ((botEquiv k S).symm c) = algebraMap k F c := by
    change (Algebra.ofId k F) ((botEquiv k S) ((botEquiv k S).symm c)) = _
    rw [AlgEquiv.apply_symm_apply]; rfl
  have e2 : (((botEquiv k S).symm c : (⊥ : IntermediateField k S)) : S) = algebraMap k S c := by
    rw [botEquiv_symm]; rfl
  rw [e1, e2]
  by_cases hc : c = 0
  · simp [hc]
  · rw [hS c hc, hF c hc]

theorem exists_ub_isometricLiftsLE_of_isChain (K₀ : IntermediateField k S) (c : Set (Lifts k S F)) (hcs : c ⊆ isometricLiftsLE K₀)
    (hc : IsChain (· ≤ ·) c) (y : Lifts k S F) (hy : y ∈ c) :
    ∃ ub ∈ isometricLiftsLE K₀, ∀ z ∈ c, z ≤ ub := by
  refine ⟨Lifts.union c hc, ⟨?_, fun z => ?_⟩, fun z hz => Lifts.le_union c hc hz⟩
  · rw [Lifts.carrier_union]; exact iSup_le fun i => (hcs i.2).1
  · haveI : Nonempty c := ⟨⟨y, hy⟩⟩
    have dir : Directed (· ≤ ·) (fun i : c => i.1.carrier) := by
      intro i j
      rcases hc.total i.2 j.2 with h | h
      · exact ⟨j, h.1, le_rfl⟩
      · exact ⟨i, le_rfl, h.1⟩
    have hz : (z : S) ∈ ((⨆ i : c, i.1.carrier : IntermediateField k S) : Set S) := by
      rw [← Lifts.carrier_union c hc]; exact z.2
    rw [coe_iSup_of_directed dir, Set.mem_iUnion] at hz
    obtain ⟨i, hi⟩ := hz
    obtain ⟨h, hh⟩ := Lifts.le_union c hc i.2
    have e : z = inclusion h ⟨z, hi⟩ := rfl
    rw [e, hh]
    exact (hcs i.2).2 _

end
end Desingularization.SemistableReduction.EquivariantActions.HahnSeriesEmbedding
