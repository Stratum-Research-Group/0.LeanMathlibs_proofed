import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSliceGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitLocusBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting
universe u

namespace PrincipalUnitRatio
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [Algebra k (WittVector p O)]

def ratio {V : PerfectCompleteValuation p O} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F} {i : ℕ} (a b : StableRationalIdeal V B T i) :
    RationalPowerRatio (T.X' i).F where
  num := { J := a.J, D := a.D, pos := a.hD, q := ⟨a.hJ.1, a.hJ.2.1, a.hJ.2.2.1⟩ }
  den := { J := b.J, D := b.D, pos := b.hD, q := ⟨b.hJ.1, b.hJ.2.1, b.hJ.2.2.1⟩ }

theorem principalUnitRatioLocus_eq_unitLocus {V : PerfectCompleteValuation p O} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : CubeTower B.F) (i : ℕ) (a b : StableRationalIdeal V B T i)
    (W0 : PointSpace k (T.Kf (i+1))) : principalUnitRatioLocus T i a b W0 = Slices.unitLocus (T.X' i).F W0 (ratio a b) (T.μ i) := rfl

end
end PrincipalUnitRatio

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
