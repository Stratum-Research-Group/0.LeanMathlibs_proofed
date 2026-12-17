import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.CountableTranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientModelDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowupModelDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightZeroIdealOfGrading
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowupComapOfAdmissible
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionNormalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace TorusTowerExtension.ExtensionPullback
section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem pullToExtension_eq_spanIn_of_dominates [FaithfulSMul k K] (hv : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) (J : IdealSheaf k K)
    {R R' : Subalgebra k K'} {R1 : Subalgebra k K} (hR1 : R1 ∈ X) (hd1 : Dominates (comapBase (K := K) R) R1)
    (hdom : Dominates R' R) (hl : IsLocalSubalgebra (comapBase (K := K) R')) :
    pullToExtension X J R' = spanIn R' (pullToExtension X J R) := by
  have hS : {f | ∃ R2 ∈ X, Dominates (comapBase (K := K) R') R2 ∧ f ∈ J R2} =
      {f | ∃ R2 ∈ X, Dominates (comapBase (K := K) R) R2 ∧ f ∈ J R2} := by
    ext f
    constructor
    · rintro ⟨R2, hR2, hd2, hf⟩
      have := hv.dom_eq hX hR2 hR1 hl hd2 (ToricExtensionRegularity.dominates_trans (ToricExtensionRegularity.dominates_comapBase hdom) hd1)
      subst this
      exact ⟨R2, hR2, hd1, hf⟩
    · rintro ⟨R2, hR2, hd2, hf⟩
      exact ⟨R2, hR2, ToricExtensionRegularity.dominates_trans (ToricExtensionRegularity.dominates_comapBase hdom) hd2, hf⟩
  unfold pullToExtension
  rw [hS]
  exact (ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le hdom.1 _).symm

end
end TorusTowerExtension.ExtensionPullback

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
