import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.TaylorPolydiscs.DeckGroupBreaks
import Desingularization.SemistableReduction.TaylorPolydiscs.HullDenseOrbit
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.SeparableDenseOrthonormalFamily
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.IntegralCoordinateDegree
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]

include p in
theorem hullDenseOrbitAfterExtension : HullDenseOrbitAfterExtension k :=
  hullDenseOrbitAfterExtension_of_fiberSystems (fiberSystemBaseChangeVolume k p) (taylorPolydiscGenericIsFiberSystem k p) tensorNormMultiplicative smallExtensionEmbeds SeparableLocus.exists_gaussField_taylorMap Desingularization.AbsorbingWords.smallEmbeddingExtendsToRingEquiv

theorem existsDenseOrthonormalFamilyOfSeparable : ExistsDenseOrthonormalFamilyOfSeparable.{u} p := existsDenseOrthonormalFamilyOfSeparable_of_degreeBound exists_ambient_algClosed_valuedField integralCoordinateDegreeBound

theorem existsTateExpansionHull_of_oneParameterSubgroup (hU : UnipotentFrames.ExistsOneParameterSubgroupInClosure.{u} p) : ExistsTateExpansionHull k :=
  existsTateExpansionHull_of_hullSupNormAttained k p hullSupNormAttained (hullDenseOrbitAfterExtension k p) hU (existsDenseOrthonormalFamilyOfSeparable p)

theorem existsHullOver_of_existsOneParameterSubgroupInClosure (hU : UnipotentFrames.ExistsOneParameterSubgroupInClosure.{u} p) : AffinoidFrames.ExistsHullOver k p :=
  existsHullOver_of_existsTateExpansionHull (existsTateExpansionHull_of_oneParameterSubgroup k p hU) (tateExpansionHullPoints k p) (fiberSystemBaseChangeVolume k p) (existsBigExtension k)

end Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria
