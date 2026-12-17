import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.ClosureModelPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.NormalVarietyAxiomInstances
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkImageRegularity
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

namespace NormalSchemeOfIntegrallyClosed

theorem pullback_congr {k K : Type u} [CommRing k] [Field K] [Algebra k K] {W : PointSpace k K} {J J' : IdealSheaf k K}
    (h : ∀ R ∈ W, J R = J' R) (R' : Subalgebra k K) : pullback W J R' = pullback W J' R' := by
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, h R hR ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩

theorem pullbackAlong_congr {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [Field KH] [Algebra k KH] {W : PointSpace k K}
    {O : Subalgebra k K} {ρ : O →ₐ[k] KH} {I I' : IdealSheaf k K} (h : ∀ R ∈ W, I R = I' R) (S : Subalgebra k KH) :
    pullbackAlong W O ρ I S = pullbackAlong W O ρ I' S := by
  unfold pullbackAlong
  congr 1
  ext z
  constructor
  · rintro ⟨x, RY, hRY, hle, hx, hy, rfl⟩
    exact ⟨x, RY, hRY, hle, h RY hRY ▸ hx, hy, rfl⟩
  · rintro ⟨x, RY, hRY, hle, hx, hy, rfl⟩
    exact ⟨x, RY, hRY, hle, (h RY hRY).symm ▸ hx, hy, rfl⟩

theorem isNormalScheme_of_isIntegrallyClosed_point {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)
    (h : ∀ x, IsIntegrallyClosed (M.point x)) : Desingularization.LogResolution.ExistenceOfResolution.IsNormalScheme S :=
  fun x => ⟨inferInstance, ((stalkRegularityIffImage k K S M x).2).2 (h x)⟩

end NormalSchemeOfIntegrallyClosed

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
