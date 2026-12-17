import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TranscendentalEvaluation
open Polynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem extendTranscendental_support (P : UntiltPoint V k K') [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ) :
    (extendTranscendental P T hT t).R = extensionSupport P T hT t := rfl

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
