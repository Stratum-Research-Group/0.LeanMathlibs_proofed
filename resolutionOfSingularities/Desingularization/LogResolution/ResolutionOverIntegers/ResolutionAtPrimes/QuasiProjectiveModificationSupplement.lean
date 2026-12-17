import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationProjectivityConditions
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.QuasiProjectiveModification
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusOpenOverInt
namespace Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.QuasiProjectiveModificationSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IsBlowupRestrict : Prop :=
  ∀ {X X' : Scheme.{u}} (b : X' ⟶ X) (J : X.IdealSheafData) (V : X.Opens),
    _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf b J → _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf (b ∣_ V) (J.comap V.ι)

end

end Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.QuasiProjectiveModificationSupplement
