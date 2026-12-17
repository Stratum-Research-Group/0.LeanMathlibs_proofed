import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.FramesReturnOfLambdaHypotheses
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.TorusCoordinateAdmissibility
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullCoverCubeOfTube
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullExtensionFrameProperties
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PBasisWithDualDerivations
universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.PolynomialApproximationChart in
theorem resolutionOfRankSuccResolution_of_frameAdmissibleOfTorusCoordinate (hGE : ExistsPBasisWithDualDerivations k) (hFrameAdmissibleTorusCoord : FrameAdmissibleOfTorusCoordinate k) (hRet : RelativeEquivalenceOfWalls k)
    (hCF : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeProperties k) (hLF : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizationProperties k) (hNullExtensionFrameProps : NullExtensionFrameProperties k) :
    Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ResolutionOfRankSuccResolution k := by
  intro A m hm H
  obtain ⟨e, s, δ, D, hG⟩ := hGE A.K (essFiniteType_of_torusVarietyWithBoundary A.F)
  refine hRet s δ D A hG ?_
  intro J₀ F₀ c₀ pp₀ hloc M M₀ N₁ C i lam F' c'' hpp hne cval hirr _ _
  obtain ⟨sl, c', Nf, -, hlocC, -, -, -, hM, hNf⟩ := hne.loc
  have hcf := hCF ⟨A.K, A.j, F₀, c₀, pp₀⟩ C i Unit (fun _ => lam) (fun _ => N₁) hne.cube
  have hlf := hLF A J₀ F₀ c₀ hloc
  have hnef := hNullExtensionFrameProps s δ D ⟨A.K, A.j, F₀, c₀, pp₀⟩ M M₀ N₁ C i lam F' c'' hpp hne
  have hnull : HasNullFamily c'' lam := by
    refine ⟨Nf, ?_, fun l => ⟨(hNf l).1, hasPolynomialApproximation_of_isAdaptedToChart _ _ (hNf l).2⟩⟩
    rw [hM]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hwt : ∃ b : Fin C.j, lam ∈ F'.G.pc (Pi.single b 1) := by
    obtain ⟨b, hb⟩ := TorusCoordinateAdmissibility.exists_mem_component_single_of_isCubeOneVariable hne.cube
    exact ⟨b, by rw [hlocC.G_eq]; exact hb⟩
  have hadm : LocalizedFrame.IsAdmissible (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k) :=
    hFrameAdmissibleTorusCoord _ lam (TorusCoordinateAdmissibility.admissibleWithTorusCoordinate_of_mem_component ⟨CodimensionBound.chainMovesConstantsByRadius c'', hnull,
      (show ScalesOnChartRings c'' lam from scalesOnChartRings_of_isNullFrameOver hne), hnef.1⟩ hwt)
  have hC1 : LocalizedFrame.effectiveDim (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k) = C.effectiveDim := by
    show F'.G.effectiveDimension.toNat = C.F.G.effectiveDimension.toNat
    rw [hlocC.G_eq]
  have hB1 : LocalizedFrame.effectiveDim (⟨A.K, A.j, F₀, c₀, pp₀⟩ : LocalizedFrame k) = A.effectiveDim := by
    show F₀.G.effectiveDimension.toNat = A.F.G.effectiveDimension.toNat
    rw [hloc.G_eq]
  have hC2 : LocalizedFrame.rank (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k) = C.rank := by
    show F'.G.rank = C.F.G.rank
    rw [hlocC.G_eq]
  have hB2 : LocalizedFrame.rank (⟨A.K, A.j, F₀, c₀, pp₀⟩ : LocalizedFrame k) = A.rank := by
    show F₀.G.rank = A.F.G.rank
    rw [hloc.G_eq]
  have hn : LocalizedFrame.effectiveDim (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k) = A.effectiveDim := by rw [hC1, hcf.1, hB1]
  have hrk : LocalizedFrame.rank (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k) = A.rank + 1 := by
    rw [hC2, hcf.2.1, hB2, Fintype.card_unit]
  have hcod := hnef.2.1 m (hlf.2.2.2.2.1 m hm)
  exact H _ hadm hn hrk hcod (principalIdeal lam) _ (Real.log cval) hnef.2.2.1 hnef.2.2.2 hirr

theorem resolutionOfRankSuccResolution_of_principalSliceForAll (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (Cc : OrderCalculus k) (hPS : PrincipalSliceForAll k)
    (hCF : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeProperties k) (hLF : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizationProperties k)
    (hGaussBoundRules : Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussBoundRules k) (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtensionLaws k)
    (hGaussPointExistsUnique : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.GaussPointExistsUnique k) (hI : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealSheafProperties k) (hN2 : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupUniversalProperties k)
    (hAC : Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.CodimensionBound.AppendStableMemberPreservesCodimLE k) (hSpaceIsNormalizedBlowup : Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.SpaceIsNormalizedBlowup k) (hV : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.VarietyProperties k)
    (hSt : Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrictlyStableIdealProperties k)
    (hAl : ExistsNullCubeLocalizationWithTube k) (hNF : NullFamilyOfCover k) (hJJ : PowUniformizerLeJacobianIdeal k) (hRL : RelativeEquivalenceOfLocalizations k) (hNS : UnitIdealDominatesOnNullFrame k) (hNB : NearOnWallExtendsToBand k)
    (hNE : StableIdealExtendsToCube k) : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ResolutionOfRankSuccResolution k :=
  resolutionOfRankSuccResolution_of_frameAdmissibleOfTorusCoordinate k (exists_pBasisWithDualDerivations k) (TorusCoordinateAdmissibility.frameAdmissibleOfTorusCoordinate k hGaussBoundRules hSA hPowerSeriesHomExtensionLaws hGaussPointExistsUnique hI hN2)
    (relativeEquivalenceOfWalls_of_relativeEquivalenceOfLocalizations k L Fm Cc hPS hAl hNF hJJ hRL hNS hNB hNE) hCF hLF
    (nullExtensionFrameProperties_of_cubeProperties k hCF hLF hAC hSpaceIsNormalizedBlowup hV hI hSt)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
