import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.NormalizedStrictTransformOpen
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MapLocalSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MapIdealSheaf
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.OpenSubspaceTransport end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.OpenSubspaceTransport
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SubalgebraTransport end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SubalgebraTransport
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.IdealPushforward end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.IdealPushforward

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosureEquiv
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.OpenSubspaceTransport
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SubalgebraTransport 
universe u

variable {Λ : Type u} [CommRing Λ]

section
variable {K KY K0 : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field KY] [Algebra Λ KY]
  [Field K0] [Algebra Λ K0] [FaithfulSMul Λ K0]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosureEquiv.normalizedClosure_comp_algEquiv (hB : ChartAxioms Λ) (V : PointSpace Λ KY) (η : Subalgebra Λ KY) (ρ : η →ₐ[Λ] K)
    (φ : K ≃ₐ[Λ] K0) : normalizedClosure V η (φ.toAlgHom.comp ρ) = mapPointSpace φ (normalizedClosure V η ρ) := by
  ext S0
  show (∃ A : Subalgebra Λ KY, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ spec A ⊆ V ∧ A ≤ η ∧
      S0 ∈ spec (normalization ((A.comap η.val).map (φ.toAlgHom.comp ρ)))) ↔
    (∃ A : Subalgebra Λ KY, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ spec A ⊆ V ∧ A ≤ η ∧
      mapSubalgebra φ.symm S0 ∈ spec (normalization ((A.comap η.val).map ρ)))
  refine exists_congr fun A => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  have e1 : (A.comap η.val).map (φ.toAlgHom.comp ρ) = mapSubalgebra φ ((A.comap η.val).map ρ) := by
    unfold mapSubalgebra; rw [Subalgebra.map_map]
  rw [e1, ← mapSubalgebra_normalization φ hB, Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.OpenSubspaceTransport.mem_spec_mapSubalgebra_iff hB φ]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosureEquiv
