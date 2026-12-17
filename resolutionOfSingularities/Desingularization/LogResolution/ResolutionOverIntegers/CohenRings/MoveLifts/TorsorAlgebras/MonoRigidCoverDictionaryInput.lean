import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.DictionaryInput
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChartFamilyOfMonoRigid
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.DeltaAtBoundaryPointsBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TiltPointRestriction.DictionaryInputWithoutBase
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartPairDictionary Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem dictionaryInputWithBaseOfMonoRigidCover (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] [Field kb]
    [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (hΔ : ExistsDeltaAtBoundaryPoints p Λ kb) : DictionaryInputWithBaseOfMonoRigidCover Vp Λ kb := by
  intro hTilt hFO hQP hTD hNat hLink hBB hJLoc hMCI hMCT hJId hQC hMonoRigidCover hUT hRho hYF hLab hUE hBJ hGLY hXLs hXLt hOvl
    hCM hPowerSeriesLifting hAtl hAJ hRDC hExC hUp hCen hPTC hOmY red mt t K₀ KV _ _ _ _ _ _ _ _ F₀ l X' V Tv r₀ N hRed hWP hsc hBig
    hAlg hWin hZ
  have hFp : X'.F.p = p := X'.pEq.trans F₀.pe
  obtain ⟨-, hBase, hSemi, hCy, hRB⟩ := id hWP
  have hr2 : 2 ≤ r₀ := two_le_of_existsDeltaAtBoundaryPoints Vp hΔ red t X'.F V Tv r₀ hRed ⟨hFp, hsc, hSemi, hCy, hRB, hBig, hAlg⟩
    ⟨hWin.1, hWin.2.1, hWin.2.2.1, trivial, hWin.2.2.2.2⟩ hZ
  obtain ⟨e, s, φ, hB⟩ := hRed
  obtain ⟨FV, hX, hG, hπ, hpF, TD, hTDP, hTDH⟩ := hTD hFO hQP red t s φ hB (hTilt red s t φ hB) X'.F _ V Tv r₀ hFp hsc hWin hZ
  have ek : IsSurjectiveReductionWithKernel p red t := ⟨hB.red_surj, hB.red_ker.trans hB.maxl⟩
  have hExistsWittBase : ExistsWittBase p red t := ⟨inferInstance, inferInstance, e, s, φ, hB⟩
  have hp : FV.p = p := hpF.trans hFp
  have hscV : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FV t := by
    obtain ⟨R₀, hR₀, -⟩ := hZ.1
    obtain ⟨F', hX', hπ', hG', -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.InvertibleBoundaryChart.exists_invertibleBoundaryVariety_of_windowHypotheses hB
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p kb Λ red e mt s t φ hB) X'.F hFp hsc hWin ⟨R₀, hR₀⟩
    rw [show FV = F'.toEquivariantBoundaryVariety from Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase.equivariantBoundaryVariety_ext (hX.trans hX'.symm) (hG.trans hG'.symm) (hπ.trans hπ'.symm)
      (hp.trans F'.pe.symm)]
    exact F'.algebraMap_mem_boundaryIdeal
  have hBO : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) := hBase N rfl
  have hN : 1 ≤ N := hBO.1
  have hStd : StandingHypotheses p F₀ X' V Vp N := ⟨hWin.2.1, hWin.2.2.1, hWin.2.2.2.1, hWin.1⟩
  have hSup : TiltStandingHypotheses Vp red X'.F FV V ek := ⟨hExistsWittBase, hsc, hRB, hX, hG, hπ, hpF, hp, hscV, hAlg, hSemi⟩
  have hTv : ∀ R ∈ V, ∃ g, Tv R = spanIn R {g} ∧ pullback X'.F.X X'.F.π R = spanIn R {g ^ r₀} := fun R hR => by
    obtain ⟨g, -, hg⟩ := hWin.2.2.2.2.2.1.2.2 R hR
    exact ⟨g, hg, hWin.2.2.2.2.2.2.1 R hR g hg⟩
  obtain ⟨hNC, hRC⟩ := hNat red t F₀ N X' V hN F₀.pe hBO hExistsWittBase hAlg hSemi hStd
  obtain ⟨m, L, hgood⟩ := hLink red t FV TD ek F₀ N X' V hTDP hTDH hExistsWittBase hscV hX hG hπ hp hN hAlg hSemi hStd hZ.1 hNC hRC
  have hbd : ∀ a, ∃ RB ∈ spec (L a).tauData.cB.A, (1 : K₀) ∉ F₀.π RB := by
    intro a
    have hR0V : (L a).doubleChart.R0 ∈ V := (L a).tauData.c.sub (L a).tauData.mem
    have h1 := (L a).doubleChart.R0_bd
    rw [hX, hπ, pullback_pullback_of_mem hR0V] at h1
    exact hBB t F₀ N X' V (L a).doubleChart.R0 (L a).tauData.toGradedChartAtPoint hStd h1
  obtain ⟨r, M'', hρ⟩ := hRho hJLoc hMCI hJId red t FV TD ek F₀ N X' V hX hG hπ hp hN F₀.pe hBO hExistsWittBase hAlg hStd m L
    (fun a => (hgood.2.1 a).elim fun w hw => ⟨w, hw.2⟩)
  obtain ⟨γ, hα⟩ := DictionaryInput.exists_exponent_eq_mul_of_pullback_eq_pow (TD := TD) X'.F V Tv r₀ (by omega) hTv hX hπ
  obtain ⟨KY, fKY, aKY, Y, -⟩ := hYF red t FV TD ek F₀ N X' V r₀ γ hN hAlg hExistsWittBase hscV hX hG hπ hp F₀.pe hExistsWittBase hα m L
    hgood hbd r M'' hρ
  have hlab : ∀ i i', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ComponentEquationsCompatible (Y.L i) (Y.L i') := fun i i' =>
    hLab red t FV TD ek F₀ N X' V hTDP hp hExistsWittBase hscV (Y.L i) (Y.L i')
  have hU := hUE red t FV TD ek F₀ N X' V KY Y.toLinkedChartGeometry hExistsWittBase hscV hX hG hπ hp hN F₀.pe hBO hExistsWittBase hAlg hSemi hStd
  have hbj := hBJ hMonoRigidCover hMCI hMCT hUT red t FV TD ek F₀ N X' V KY Y.toLinkedChartGeometry hExistsWittBase hscV hX hG hπ hp hN F₀.pe hBO hExistsWittBase hAlg
    hSemi hStd hU
  have hgl := hGLY hJLoc red t FV TD ek F₀ N X' V KY Y.toLinkedChartGeometry hExistsWittBase hscV hX hG hπ hp hN F₀.pe hBO hExistsWittBase hAlg hSemi hStd hbj
  have hcs := hXLs red t FV TD ek F₀ N X' V KY Y.toLinkedChartGeometry hExistsWittBase hscV hX hG hπ hp hN F₀.pe hBO hExistsWittBase hAlg hSemi hStd hlab
  have hct := hXLt hMonoRigidCover hQC red t FV TD ek F₀ N X' V KY Y.toLinkedChartGeometry hExistsWittBase hscV hX hG hπ hp hN F₀.pe hBO hExistsWittBase hAlg hSemi hStd
    hlab hU hgl
  obtain ⟨At, ⟨lk⟩⟩ := hAtl hOvl hCM hPowerSeriesLifting red t FV TD ek F₀ N X' V r₀ KY Y hscV hp (by omega) hExistsWittBase hcs hct
  obtain ⟨mA, mB, c, hctor, hcM, hmA, hmB⟩ := existsMixedPresentationChain kb KY Y.FY (atlasChartPairData At)
  have pp : Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.BoundaryIdealPrincipal Y.FY := fun R hR => ⟨_, Y.FY_π R hR⟩
  have hOm := exists_chart_lift_of_move Y At lk c pp hp
    (hOmY red t FV TD ek F₀ N X' V Tv r₀ KY Y hp At.tor hSup hN F₀.pe hBO hCy hStd hr2 hTv At.isTor)
  exact ⟨DictionaryInput.dictionaryInput Y At lk c pp hctor ⟨mA, mB, hcM, hmA, hmB⟩ hAJ hRDC hExC hUp hCen hPTC hTDP hSup hX hG hπ hpF hp hN hBO
    hExistsWittBase hAlg hSemi hCy hStd hr2 hTv, hTDP, hOm⟩
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
