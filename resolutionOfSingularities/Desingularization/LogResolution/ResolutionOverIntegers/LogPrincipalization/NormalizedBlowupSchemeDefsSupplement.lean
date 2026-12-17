import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupSchemeDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefs
namespace Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupSchemeDefsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
section
universe u
variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NotMemSupportOfOneMemIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (S : Scheme.{u}) [IsIntegral S]
  (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K) (I : S.IdealSheafData) (x : S), (1 : K) ∈ M.idealOfSheaf I (M.point x) → x ∉ I.support

end

end Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupSchemeDefsSupplement
