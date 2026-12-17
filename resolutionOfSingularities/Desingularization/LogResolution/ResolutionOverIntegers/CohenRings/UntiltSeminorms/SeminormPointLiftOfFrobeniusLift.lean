import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.SeminormPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltRealization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CompleteSeminormUntilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltSeminormRealization
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

theorem completeSeminormIsUntiltNorm {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : ChartDistance.CompleteSeminormIsUntiltNorm V Λ κ red s t φ :=
  completeSeminormIsUntiltNorm_of_seminormsRealizedByUntilts V Λ κ red s t φ (ChartDistance.UntiltPointConstruction.seminormsRealizedByUntilts V κ)

theorem seminormPointLiftsToUntiltPoint_of_frobeniusLiftBase (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hB : FrobeniusLiftBase Λ p κ red s t φ) :
    SeminormPointLiftsToUntiltPoint Λ t κ p :=
  seminormPointLiftsToUntiltPoint_of_seminormsRealizedByUntilts Λ p κ red s t φ hB fun _ _ _ _ V => ChartDistance.UntiltPointConstruction.seminormsRealizedByUntilts V κ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
