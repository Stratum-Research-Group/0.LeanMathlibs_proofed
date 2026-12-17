import Desingularization.LogResolution.IsometricExtensions.FiberFinitenessAndFlatDescent
import Desingularization.LogResolution.IsometricExtensions.HullExistenceFiberProperties
universe u
namespace Desingularization.LogResolution.FiberSystems.FlatDescentAndHulls
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.FiberSystems Desingularization.Ultralimits

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem immediateAlgebraicMemClosure : ImmediateAlgebraicMemClosure.{u} p := immediateAlgebraicMemClosure_of_existsDenseOrthonormalFamily (existsDenseOrthonormalFamily p)

theorem existsHull : DeckTransformations.ExistsHull k p :=
  Desingularization.LogResolution.FiberSystems.HullExistence.existsHull_of_hullFiberProperties LinearCompactness.gaussFieldExists_of_perfectBaseField (tensorNormMultiplicative) (smallExtensionEmbeds) Desingularization.AbsorbingWords.smallEmbeddingExtendsToRingEquiv
    (unipotentDenseOrbitIsPolynomial_of_existsOneParameterSubgroup p (existsOneParameterSubgroupOfInfiniteUnitriangular p)) (immediateAlgebraicMemClosure p) approxByPolynomialsOfLeadingForms (fiberSystemBaseChangeAndVolume k p) (hullFiberProperties k p) (existsBigIsometricExtension k)

end Desingularization.LogResolution.FiberSystems.FlatDescentAndHulls
