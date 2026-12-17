import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.CodimensionBounds.CodimensionBound
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.CodimensionBounds.AppendCodimension
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.LogChartProperties
universe u
namespace Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
theorem hasCodimBound_mk_of_isCubeOneVariable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (B C : LocalizedFrame k) (i : B.K →ₐ[k] C.K) (lam : C.K) (N₁ : ℕ)
    (sl : IdealSheaf k C.K) (F' : TorusVarietyWithBoundary k C.K C.j) (c' c'' : PresentationChain F' F'.X) (m₀ : PresentationFamily F'.X)
    (hpp : Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.BoundaryIdealPrincipal F') (hc : IsCubeOneVariable B C i lam N₁) (_ : C.IsStable sl) (hl : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsLocalization C.F F' C.c c' sl)
    (_ : F'.X ⊆ normalizedBlowup C.F.X sl) (ht : c''.tor = c'.tor) (hM : c''.M = c'.M ++ [m₀]) (m : ℕ) (h : CodimensionBoundPredicate.HasCodimBound k B m) :
    CodimensionBoundPredicate.HasCodimBound k { K := C.K, j := C.j, F := F', c := c'', pp := hpp } m := by
  refine (Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.CodimensionBound.hasCodimBound_iff_hasCodimLE k _ m).2 fun w hw => ?_
  have hB := (Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.CodimensionBound.hasCodimBound_iff_hasCodimLE k B m).1 h
  have h1 := ((@cubeProperties k _ _) B C i Unit _ _ hc).2.2.1 m hB
  have h2 := ((@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.localizationProperties k _ _) C sl F' c' hl).2.2.2.2.1 m h1 w hw
  exact CodimensionBound.appendStableMemberPreservesCodimLE k (@modelProperties k _ _) (@varietyProperties k _ _) (@normalizedBlowupProperties k _ _) (@chainProperties k _ _)
    (@powerSeriesMapProperties k _ _) (@rankCodimOfCodimLE k _ _) (@codimLEOfRankCodim k _ _) F' F'.X F'.X c' c'' m₀ F'.X
    ((@spaceIsNormalizedBlowup k _ _) C.K C.j F') ⟨subset_rfl, fun _ hR => (@varietyProperties k _ _).pt F'.var hR⟩ F'.inv
    (Or.inl rfl) ht hM w hw m h2
end Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution
