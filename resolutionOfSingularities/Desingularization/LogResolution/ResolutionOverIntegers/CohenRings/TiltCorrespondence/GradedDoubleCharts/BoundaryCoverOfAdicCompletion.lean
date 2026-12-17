import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.AdicCompletionCharP
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedChartFromCharPChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.RelativeFrobeniusPBasis
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart

universe u

variable {p : ℕ} [Fact p.Prime]

theorem existsBaseDoubleChartFromZariskiChart_of_existsAdicCompletionCharP (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hC : ExistsAdicCompletionCharP.{u} p) : ExistsBaseDoubleChartFromZariskiChart Λ hB :=
  existsBaseDoubleChartFromZariskiChart_of_existsCharPChartMap Λ hB (existsCharPChartMap_of_existsAdicCompletionCharP hC)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
