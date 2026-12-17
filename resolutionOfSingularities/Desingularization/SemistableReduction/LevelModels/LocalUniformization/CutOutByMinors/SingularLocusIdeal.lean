import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.JacobianFailureLocus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.JacobianFailureLocusStability
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSingularLocusIdeal
universe u

theorem existsSingularLocusIdeal {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk)
    (hCG : ExtendByClosureProperties vk) (hS : SemistableCoordinatesPropertiesOffBoundary vk) (hJS : JacobianFailureLocusIsStable vk) (hJC : JacobianCriterionOffBoundary vk) (hSt : StrictlyStablePropertiesCoherentRadicalClosure vk) : ExistsSingularLocusIdeal vk := by
  intro A ξ hξX h1 hξt hcl
  obtain ⟨c, hc, hJξ, K', _, _, ρ, hρ, htr⟩ := exists_jacobianCriterion_and_trdeg_eq hB hS hJC hV A hξX h1 hξt
  have hX := A.F.var
  have hξU : ξ ∈ boundaryComplement A := ⟨hξX, h1⟩
  have hξV : ξ ∈ jacobianLocus A ξ c := ⟨hξU, fun _ => hJξ⟩
  have hUo := isOpenSubspace_boundaryComplement hV hI A
  have hUv : IsSeparatedVariety (boundaryComplement A) := hV.openVar A.K (boundaryComplement A) A.variety hX hUo ⟨ξ, hξU⟩
  have hcomp := hI.compl hUv (isOpenSubspace_jacobianLocus hB hV hI A hξX hξt c) ⟨ξ, hξV⟩
  have hIdl : IsCoherentIdealSheaf (boundaryComplement A) (jacobianFailureLocusIdeal A ξ c) := isCoherentIdealSheaf_reducedIdeal_compl hB hV hUv (isOpenSubspace_jacobianLocus hB hV hI A hξX hξt c) ⟨ξ, hξV⟩
    fun affineChart hA0 hsub => isNoetherianRing_of_isAffineChart hB hA0 (algebraMap_mem_of_spec_off_boundary hB A.F fun R hR => hsub hR)
  have hiff : ∀ R ∈ boundaryComplement A, (1 : A.K) ∈ jacobianFailureLocusIdeal A ξ c R ↔ R ∈ jacobianLocus A ξ c := hcomp.2.1
  obtain ⟨hbI, hbeq, -, -⟩ := hCG hX hUv hIdl
  refine ⟨c, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (boundaryComplement A) (jacobianFailureLocusIdeal A ξ c), hc, hbI, isStrictlyStable_extendFrom_jacobianFailureLocusIdeal hB hV hI hS hJS hSt A hξX hξt hcl c, ?_, ?_⟩
  · rw [hbeq ξ hξU]
    exact (hiff ξ hξU).2 hξV
  · intro R hRX hRξ h1R hbR
    have hRU : R ∈ boundaryComplement A := ⟨hRX, h1R⟩
    rw [hbeq R hRU] at hbR
    have hJ := ((hiff R hRU).1 hbR).2 hRξ
    obtain ⟨affineChart, hA0, hRA0, -⟩ := hV.pt hX hRX
    have hess : IsEssentiallyFiniteType R := ⟨affineChart, hA0.1, hA0.2.1, hRA0⟩
    have hξR : ξ ∈ spec R := (hV.gen hX hRX).2 ⟨hξX, hRξ⟩
    exact (hJC A.F.π ξ R ρ c hess hξR hρ h1R (A.F.reg R hRX h1R) htr).1 hJ

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
