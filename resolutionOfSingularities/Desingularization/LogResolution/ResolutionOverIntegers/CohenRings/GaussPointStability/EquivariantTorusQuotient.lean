import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CubeTorusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.WeightIdealCosupport
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftedMoveTorusQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.boundaryIdealGeneratedByBase_of_varietyProperties (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) : BoundaryIdealGeneratedByBase k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H R hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hu, -, -⟩ := H
  obtain ⟨Rv, hRv, -, -, -, A, -, hRA, hdv⟩ := hR
  have hloc : IsLocalSubalgebra R := (hB.spec_iff.mp hRA).1
  obtain ⟨m₁, m₂, h1, -, hU⟩ := hu Rv hRv
  have hm₁ : algebraMap K' K'' m₁ ≠ 0 := by
    intro h0; apply hU.2.1; rw [map_div₀, h0, div_zero, zero_mul]
  obtain ⟨R', hR', hdR'⟩ := WeightIdealValueSet.exists_dominated_of_mem_pullToExtension (X := X'.F.X) (J := Nn)
    (by rw [h1]; exact Submodule.subset_span rfl) hm₁
  have hdR : Dominates (comapBase (K := K') R) R' := ToricExtensionRegularity.dominates_trans (ToricExtensionRegularity.dominates_comapBase hdv) hdR'
  obtain ⟨R₃, hR₃, hd₃⟩ : ∃ R₃ ∈ F₀.X, Dominates (comapBase (K := K) R') R₃ := by
    obtain ⟨A, hA, hRA, hAX⟩ := ToricResolution.SimplicialReduction.exists_isNormalAffineChart_mem_spec_subset X'.F.var hR'
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := X'.F.idl A hA hAX
    have : f ∈ X'.F.π R' := by rw [hS R' hRA]; exact Submodule.subset_span hfS
    rw [X'.piEq R' hR'] at this
    exact WeightIdealValueSet.exists_dominated_of_mem_pullToExtension this hf0
  have hS3 : Dominates (comapBase (K := K) R) R₃ := by
    rw [← WeightIdealValueSet.comapBase_comapBase (K' := K')]; exact ToricExtensionRegularity.dominates_trans (ToricExtensionRegularity.dominates_comapBase hdR) hd₃
  apply Submodule.span_le.mpr
  rintro x ⟨R₀, hR₀, hd₀, hx⟩
  rw [X''.piEq R₀ hR₀] at hx
  apply WeightIdealValueSet.mem_spanIn_of_le hd₀.1
  change x ∈ Submodule.span R₀ _ at hx
  refine (Submodule.span_le.mpr ?_) hx
  rintro _ ⟨g, ⟨R₂, hR₂, hd₂, hg⟩, rfl⟩
  have hS2 : Dominates (comapBase (K := K) R) R₂ := ToricExtensionRegularity.dominates_trans (ToricExtensionRegularity.dominates_comapBase hd₀) hd₂
  have he : R₂ = R₃ := hV.dom_eq F₀.var hR₂ hR₃ (CubeExtension.isLocalSubalgebra_comapBase hloc) hS2 hS3
  subst he
  apply Submodule.subset_span
  refine ⟨algebraMap K K' g, Submodule.subset_span ⟨R', hR', hdR, ?_⟩,
    (IsScalarTower.algebraMap_apply K K' K'' g).symm⟩
  rw [X'.piEq R' hR']; exact WeightIdealValueSet.algebraMap_mem_pullToExtension hR₂ hd₃ hg

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.equivariantTorusQuotientOfCube_of_existsLiftOfOpenMoveOfCube (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hL : ExistsLiftOfOpenMoveOfCube k) : EquivariantTorusQuotientOfCube k :=
  cubeEquivariantTorusQuotient_of_liftMove k hL (boundaryIdealGeneratedByBase_of_varietyProperties k hB hV)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
