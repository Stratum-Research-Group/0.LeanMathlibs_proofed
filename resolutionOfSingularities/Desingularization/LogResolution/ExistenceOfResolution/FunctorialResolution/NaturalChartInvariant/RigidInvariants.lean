import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.EtaleDeformationData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.ValuationTransfer
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartPoints.NaturalChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.NaturalChartTranslation
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.SimilarityReduction
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TeichmullerExpansion.TeichmullerExpansion
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltChange.UntiltChange
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftAdditive.MoveLiftAdditive
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.InvolutionOfAdditivity
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.InvolutionOfAdditivitySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMapsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.AdditiveRingOfReduction
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.AdditiveRingOfReductionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedLocalTau
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.IdentityPrincipleOfDvrPoint
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.IdentityPrincipleOfDvrPointSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.SeminormAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.SeminormAtPrimeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.FieldsOfGivenCharacteristic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartInvariant.RigidInvariants
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartInvariant.invariant_of_rigid {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ)
    (hdx : ∀ i ∈ D.chart.C.xs, IsDomain (D.chart.S ⧸ Ideal.span {((p : ℕ) : D.chart.S), D.chart.C.coord i}))
    (hrig : ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsRigidOverBase Vp D.baseLift Bs.N) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.HasInvolution (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.toLocalTranslation D.deformation 0) := by
  obtain ⟨O₀, i1, i2, i3, V₀, hAC, hF1, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsAlgClosedPerfectUncountable p
  let e : ULift.{u} O₀ ≃+* O₀ := ULift.ringEquiv
  have hch : CharP (ULift.{u} O₀) p := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.charP_transfer e
  have hpf : PerfectRing (ULift.{u} O₀) p := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.perfectRing_transfer e
  let Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p (ULift.{u} O₀) := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.transferValuation e V₀
  have hAC' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.algClosed_transferValuation e V₀ hAC
  have hSF' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.semiF1_transferValuation e V₀ hF1
  have hN : 1 ≤ Bs.N := Bs.one_le_N
  have hpt : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TransportsPoints Vp D.baseLift Bs.N (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.toLocalTranslation D.deformation 0) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.points_of_natural_of_base_invariant Vp _ _ 0 0 D.chart.S D.baseChart.S hAC' D.chart.C D.baseChart.C D.baseLift Bs.N D.deformationRing D.deformation _ hN (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.isTauOfNaturalChart_toLocalTranslation D.deformation 0)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.fixesTorsorCoords_toLocalTranslation D.deformation 0 hN) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.lifts_points Vp D.chart.C D.baseChart.C D.baseLift Bs.N D.deformationRing D.deformation)
  have hred : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.AdditivityModReduction Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.toLocalTranslation D.deformation 0) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.additive_reduction_of_rigid Vp _ _ 0 0 D.chart.S D.baseChart.S hAC' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.chartDist_le_iff_equal_reductions Vp _ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.moveLift_additive Vp _ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.moves_respect_equivalence Vp _ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.existsMoveLift Vp _ _)
      D.chart.C D.baseChart.C D.baseLift Bs.N _ hN (fun a => Fin.elim0 a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.fixesUnusedVars_toLocalTranslation D.deformation 0) (hrig _ Vp hAC' hSF') hpt
  have hadd : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.AdditivityRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.toLocalTranslation D.deformation 0) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.additiveRingOfReduction_of_identityPrinciple Vp _ _ 0 D.chart.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.identityPrinciple_of_dvrPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.dvrPoint_of_perfectCompleteValuation Vp)) hAC' hSF' D.chart.C D.chart_isStrict.1 hdx _ hred
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.involutionOfAdditivity p _ _ 0 D.chart.S D.chart.C _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.identityOnZeroSection_toLocalTranslation D.deformation 0) hadd

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartInvariant.RigidInvariants
