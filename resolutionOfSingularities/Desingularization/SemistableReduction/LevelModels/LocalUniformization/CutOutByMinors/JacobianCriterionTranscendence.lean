import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.JacobianCriterionAway
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SemistableCoordinatesOffBoundary
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.RegularityOfSemistablePoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSingularLocusIdeal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem exists_jacobianCriterion_and_trdeg_eq (hB : SpecLocalizationProperties vk) (hS : SemistableCoordinatesPropertiesOffBoundary vk) (hJC : JacobianCriterionOffBoundary vk) (hV : VarietyProperties vk) (A : LocalizedFrame vk) {ξ : Subalgebra vk.integer A.K}
    (hξX : ξ ∈ A.variety) (h1 : (1 : A.K) ∈ A.F.π ξ) (hξt : ξ ≠ ⊤) :
    ∃ c : ℕ, 0 < c ∧ JacobianCriterion ξ (closureIdeal ξ ξ) c ∧ ∃ (K' : Type u) (_ : Field K') (_ : Algebra k K') (ρ : ξ →ₐ[vk.integer] K'),
      IsResidueMap ξ ρ ∧ Algebra.trdeg k A.K = (c : ℕ) + Algebra.trdeg k K' := by
  have hX := A.F.var
  have hξloc : IsLocalSubalgebra ξ := NormalizedClosureRestrictionProperties.isLocalSubalgebra_of_mem hV hX hξX
  obtain ⟨affineChart, hA0, hξA0, -⟩ := hV.pt hX hξX
  have hess : IsEssentiallyFiniteType ξ := ⟨affineChart, hA0.1, hA0.2.1, hξA0⟩
  have hh : ∀ a : k, algebraMap k A.K a ∈ ξ := algebraMap_mem_of_one_mem_boundaryIdeal A.F hξX h1
  obtain ⟨C⟩ := A.F.reg ξ hξX h1
  have hm : C.m = 0 := LogCharts.RegularityOfSemistableCharts.numVertices_eq_zero ξ C hh
  have hC : IsSemistableCoordinates C := Or.inl hm
  have hr0 : C.r = 0 := JacobianCriterionOffBoundary.monomialRank_eq_zero_of_one_mem hB C hξloc h1
  have hmem := (hS.mem C hess hC h1).2.2.2.1
  have he : Set.range (fun i => (C.e i : A.K)) = ∅ := by
    rw [Set.range_eq_empty_iff]; rw [hr0]; infer_instance
  have hall : ∀ q : k × (Fin C.r → ℤ), q ∈ C.monoid := fun q s => by have := s.2; omega
  have ht : {f : A.K | ∃ q ∈ C.monoid, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ C.monoid ∧ f = monomialTerm C.e q} = ∅ :=
    Set.eq_empty_of_forall_notMem fun f ⟨_, _, _, hn, _⟩ => hn (hall _)
  have hnon : nonunitsIn ξ = span ξ (Set.range C.y) := by rw [hmem, ht, Set.empty_union]
  have hcl : closureIdeal ξ ξ = nonunitsIn ξ := by
    ext f; exact ⟨fun h => h.2 le_rfl, fun h => ⟨h.1, fun _ => h⟩⟩
  have hcut : ClosureCutOutByCoordinates A.F.π ξ ξ 0 C.c := ⟨C, Function.Embedding.refl _, hC, hr0, by rw [hcl, he, Set.empty_union]; exact hnon⟩
  haveI : IsLocalRing ξ := hB.loc_iff.1 hξloc
  obtain ⟨K', _, _, ρ, hρ⟩ := JacobianCriterionOffBoundary.exists_isResidueMap hB (ξ := ξ) hh
  have hξs : ξ ∈ spec ξ := hB.self hξloc
  obtain ⟨ξ', hξ', hcl', -, -, htr⟩ := hS.face C hess hC h1 ∅ Finset.univ
  have hcleq : closureIdeal ξ' ξ = closureIdeal ξ ξ := by
    rw [hcl', hcl, hnon]; simp
  have heq := CutOutProperties.eq_of_closureIdeal_eq hξs hξ' hcleq
  subst heq
  have htr' : Algebra.trdeg k A.K = (C.c : ℕ) + Algebra.trdeg k K' := by
    rw [htr K' ρ hρ]; simp
  have hpos : 0 < C.c := by
    rcases Nat.eq_zero_or_pos C.c with h0 | h0
    · exfalso; apply hξt; rw [eq_top_iff]; intro x _
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA0.2.1 x
      have hA0ξ : affineChart ≤ ξ := ((hB.spec_iff.1 hξA0).2).1
      have hbU : IsUnitIn ξ b := by
        by_contra hn
        have hbn : b ∈ nonunitsIn ξ := ⟨hA0ξ hb, hn⟩
        rw [hnon] at hbn
        have hy : Set.range C.y = ∅ := by rw [Set.range_eq_empty_iff, h0]; infer_instance
        rw [hy] at hbn
        simp [span] at hbn
        exact hb0 hbn
      rw [div_eq_mul_inv]; exact mul_mem (hA0ξ ha) hbU.2.2
    · exact h0
  exact ⟨C.c, hpos, (hJC A.F.π ξ ξ ρ C.c hess hξs hρ h1 (A.F.reg ξ hξX h1) htr').2 hcut, K', inferInstance,
    inferInstance, ρ, hρ, htr'⟩

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSingularLocusIdeal
