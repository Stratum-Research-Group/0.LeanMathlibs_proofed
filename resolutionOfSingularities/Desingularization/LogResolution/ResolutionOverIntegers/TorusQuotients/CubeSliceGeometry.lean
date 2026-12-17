import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SliceMonomialBounds
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [Algebra k (WittVector p O)]

def principalUnitRatioLocus {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : CubeTower B.F) (i : ℕ) (a b : StableRationalIdeal V B T i)
    (W0 : PointSpace k (T.Kf (i+1))) : PointSpace k (T.Kf (i+1)) :=
  {R' | R' ∈ W0 ∧ ∃ a' b' : T.Kf (i+1), pullToExtension (T.X' i).F.X (idealPow a.J b.D) R' = spanIn R' {a'} ∧
    pullToExtension (T.X' i).F.X (idealPow b.J a.D) R' = spanIn R' {b'} ∧ IsUnitIn R' (T.μ i ^ (a.D * b.D) * b' / a')}

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting
