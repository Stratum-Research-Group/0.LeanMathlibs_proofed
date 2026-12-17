import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.PullbackPowerExponents
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChartFamilyOfMonoRigid
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TiltPointRestriction.DictionaryInputWithoutBase
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.DictionaryInput
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartPairDictionary Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {red : Λ →+* kb}
  {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [FaithfulSMul Λ K₀] [Field KV] [Algebra Λ KV]
  [FaithfulSMul Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {KY : Type u} [Field KY] [Algebra kb KY]

set_option maxHeartbeats 800000 in
noncomputable def dictionaryInput (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (At : TranslatedCoordinateAtlas Y.FY) (lk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.AtlasAgreement Y At)
    (c : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.PresentationChain Y.FY Y.FY.X) (pp : Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.BoundaryIdealPrincipal Y.FY) (hctor : c.tor = (atlasChartPairData At).tor)
    (hch : ∃ mA mB : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.PresentationFamily Y.FY.X, c.M = [mA, mB] ∧
      (∀ R, ∀ q ∈ mA.presentationsAt R, ∃ i, (∃ R₀ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec ((atlasChartPairData At).A i), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.Dominates R R₀) ∧
        IsMixedTaylorPresentation ((atlasChartPairData At).CA i) (atlasChartPairData At).T q) ∧
      (∀ R, ∀ q ∈ mB.presentationsAt R, ∃ i, (∃ R₀ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec ((atlasChartPairData At).A i), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.Dominates R R₀) ∧
        IsMixedTaylorPresentation ((atlasChartPairData At).CB i) (atlasChartPairData At).T q))
    (hAJ : ChartExponentEqTiltExponentOfVanishing Vp Λ kb) (hLiesOverIffCompatReduction : LiesOverIffHasCompatibleReduction Vp Λ kb) (hExC : ExistsPointOverOnChart Vp Λ kb) (hUp : ExistsCentredLiftInCharts Vp Λ kb)
    (hCen : ExistsIntegralChart Vp kb) (hPTC : ExistsOpenMovePointOnLinkedChart Vp Λ kb) (hTDP : BoundaryComponentsPrime TD) (hSup : TiltStandingHypotheses Vp red X'.F FV V ek)
    (hX : FV.X = V) (hG : FV.G = X'.F.G) (hπ : FV.π = pullback X'.F.X X'.F.π) (hpF : FV.p = X'.F.p) (hp : FV.p = p)
    (hN : 1 ≤ N) (hBO : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N)) (hExistsWittBase : ExistsWittBase p red t) (hAlg : MonicPolynomialsHaveRoots Vp)
    (hSemi : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp kb) (hCy : UntiltFieldIsValued Vp) (hStd : StandingHypotheses p F₀ X' V Vp N) (hr2 : 2 ≤ r₀)
    (hTv : ∀ R ∈ V, ∃ g, Tv R = spanIn R {g} ∧ pullback X'.F.X X'.F.π R = spanIn R {g ^ r₀}) :
    CorrespondenceData Vp Λ kb red X'.F V Tv r₀ (fun P Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t => IsMove (some N) X' P Q true) :=
  { FV := FV, FV_X := hX, FV_G := hG, FV_π := hπ, FV_p := hpF, tiltData := TD, A := bundledFrame Y.FY c pp, D := atlasChartPairData At,
    tor_eq := hctor, r₀_eq := lk.hr₀, chain := hch, ib := Y.ib,
    prod := productStructure Y At lk c pp (boundaryIdeal_eq_spanIn_image_pullback Y), hp := hp, ek := ek,
    zc := fun i => (Y.L (lk.e i)).doubleChart.zc, kap := fun i => (Y.L (lk.e i)).doubleChart.kap, J := fun i => (Y.L (lk.e i)).doubleChart.P.J,
    hJ := fun i => (Y.L (lk.e i)).doubleChart.P.hJ, r' := fun i => (Y.L (lk.e i)).doubleChart.P.numUnmatched, lab := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartPairDictionary.labelEquiv Y At lk,
    nB := fun i => (Y.L (lk.e i)).tauData.cB.n, τ := fun i => Y.τ (lk.e i), t0 := fun _ => Y.t0 _, add := fun _ => Y.add _,
    unr := fun i => torsorAlgebraFormallyUnramified (p := p) kb _ _ _ _ _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartPairDictionary.labelEquiv Y At lk i) (Y.L (lk.e i)).doubleChart.P.hJ,
    ft := fun i => reducedChartAlgebraCondition (p := p) Λ kb red t ek KV _ _ _ (Y.L (lk.e i)).doubleChart.kap _ _ (Y.L (lk.e i)).doubleChart.zc.chart.1,
    sπ := firstSectionModUniformizer Y At lk, tπ := secondSectionModUniformizer Y At lk, sκ := sMap_algebraMap Y At lk, tκ := tMap_algebraMap Y At lk, Xmem := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartPairDictionary.coord_mem_chartAlgebra Y At lk,
    sX := sMap_coord Y At lk, tX := tMap_coord Y At lk, σA := firstRadiusIndexEquiv Y At lk, σB := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartPairDictionary.secondRadiusIndexEquiv Y At lk, θAmem := firstTheta_mem_chartAlgebra Y At lk,
    θBmem := secondTheta_mem_chartAlgebra Y At lk, sθ := sMap_theta Y At lk, tθ := tMap_theta Y At lk, bY := baseCoordOnChart Y At lk, bix := baseCoordIndexEmbedding Y At lk,
    b_ω := coe_secondaryCoord_eq_omega Y At lk, t_eq := exists_lift_tMap_eq_comp_tau Y At lk, inv := exists_lift_of_tMap_neg Y At lk, cen := hCen _ _,
    RD := fun i ζ P hval => liesOver_iff_exists_reduction Y At lk c pp hLiesOverIffCompatReduction X'.F hSup hp i ζ P hval,
    pointTransfer := fun i P j' τ₀ ξ ξe ρ β ρB e1 e2 e3 e4 e5 e6 => hPTC red t FV TD ek F₀ N X' V Tv r₀ (Y.L (lk.e i)) (Y.τ (lk.e i))
      hp hX hG hπ hN F₀.pe hBO hExistsWittBase hAlg hSemi hCy hStd hr2 hTv (Y.isTau _) P j' τ₀ ξ ξe ρ β ρB e1 e2 e3 e4 e5 e6,
    exOver := fun P => exists_liesOver Y At lk c pp hExC hUp X'.F hSup P, model := hStd.2.2.2, TvPi := hTv, αJ' := (by
      intro i k hk P j' τ₀ _ _
      rw [hAJ red t FV TD ek (Y.L (lk.e i)).doubleChart hTDP k hk (DictionaryInput.coordinate_mem_nonUnitsIn_basePoint (Y.L (lk.e i)) k hk)]
      congr 1),
    coefA := fun i q hq => (mixedPresentationHasCoeffsInChart kb KY _ _ _ q ((atlasChartPairData At).chart i).1 ((atlasChartPairData At).etale i).1 ((atlasChartPairData At).sep i).1
      ((atlasChartPairData At).T_mem i) hq).1,
    coefB := fun i q hq => (mixedPresentationHasCoeffsInChart kb KY _ _ _ q ((atlasChartPairData At).chart i).1 ((atlasChartPairData At).etale i).2 ((atlasChartPairData At).sep i).2
      ((atlasChartPairData At).T_mem i) hq).1,
    coefT := fun i => hasCoeffsIn_expansion_of_isGradedSubalgebra (bundledFrame Y.FY c pp) (atlasChartPairData At) i ((productStructure Y At lk c pp (boundaryIdeal_eq_spanIn_image_pullback Y)).graded i).1,
    chartGerm := fun a => Fin.natAdd l (Fin.cast lk.hr a), Xw := fun a => (by
      refine ⟨fun b => torusWeight l TD.r (Fin.cast lk.hr a) b, ?_, fun a' => ?_⟩
      · show At.X a ∈ _
        rw [lk.hX a]; exact Y.FY_G _ _ (tiltCoord_mem_weightSpace _)
      · exact (weight_natAdd (TD := TD) _ _).trans (if_congr (Fin.cast_injective _).eq_iff rfl rfl)), θAw := fun i m => (by
      obtain ⟨g, hg, hgw⟩ := CoordinateWeights.radiusCoord_exists_weight (Y.L (lk.e i)).doubleChart m
      refine ⟨g, ?_, fun a' => hgw _⟩
      have e2 : ((atlasChartPairData At).CA i).θ (firstRadiusIndexEquiv Y At lk i m) = Y.ib ((Y.L (lk.e i)).doubleChart.radiusCoord m) := by
        refine (lk.hθA i _).trans ?_
        congr 2
      rw [e2]; exact Y.FY_G _ _ hg) }
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.DictionaryInput
