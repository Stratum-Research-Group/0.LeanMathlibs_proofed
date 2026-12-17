import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveEquivariance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TeichmullerExpansion.TeichmullerExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData {p : ℕ} [Fact p.Prime] {sB s : ℕ} (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Bs.X.V) where
  chart : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p
  colors : Fin s → Finset (Fin chart.n)
  exponents : Fin chart.n → ℕ
  chart_isStrict : chart.IsStrictWithColours X colors exponents
  chart_isOpenImmersion : IsOpenImmersion chart.c
  baseChart : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Bs.X.V p
  baseColors : Fin sB → Finset (Fin baseChart.n)
  baseExponents : Fin baseChart.n → ℕ
  baseChart_isStrict : baseChart.IsStrictWithColours Bs.X baseColors baseExponents
  baseChart_isOpenImmersion : IsOpenImmersion baseChart.c
  baseLift : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p baseChart.C 0 chart.C
  exists_reduction_comm : ∃ f : (baseChart.S ⧸ Ideal.span {baseChart.C.equation p}) →+* (chart.S ⧸ Ideal.span {chart.C.equation p}),
    f.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp baseLift.L.Φ ∧
    Spec.map (CommRingCat.ofHom f) ≫ baseChart.c = chart.c ≫ ρ
  deformationRing : Type u
  [deformationRingCommRing : CommRing deformationRing]
  deformation : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p baseLift Bs.N deformationRing

attribute [instance] _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.deformationRingCommRing

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.IsNaturalImage {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ)
    (J : D.deformationRing →+* WittVector p O) (j' : D.chart.S →+* WittVector p O) : Prop :=
  Ideal.span {J D.deformation.FFn} = Ideal.span {j' (D.chart.C.equation p)} ∧
  ∃ φ : Localization.Away (Ideal.Quotient.mk (Ideal.span {D.deformation.FFn}) D.deformation.g) →+* WittVector p O ⧸ Ideal.span {J D.deformation.FFn},
    (∀ s₁ : D.deformationRing, φ (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {D.deformation.FFn}) s₁)) = Ideal.Quotient.mk _ (J s₁)) ∧
    ∀ s, φ (D.deformation.tS s) = Ideal.Quotient.mk _ (j' s)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.IsNaturalPoint {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ)
    (j : D.chart.S →+* WittVector p O) (β : Fin D.baseChart.n → O) (J : D.deformationRing →+* WittVector p O) : Prop :=
  J.comp D.deformation.ι₁ = j ∧ (∀ b, J (D.deformation.bv b) = WittVector.teichmuller p (β b))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.TiltRelated {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ)
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (τb : (D.chart.S ⧸ Ideal.span {((p : ℕ) : D.chart.S)}) →+* O) (β : Fin D.baseChart.n → O)
    (τb'' : (D.chart.S ⧸ Ideal.span {((p : ℕ) : D.chart.S)}) →+* O) : Prop :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb'')) ∧
  ∀ j : D.chart.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp D.chart j → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp D.chart.C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) →
  ∀ J : D.deformationRing →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.IsNaturalPoint D j β J → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (J D.deformation.FFn) →
  ∀ j' : D.chart.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.IsNaturalImage D J j' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp D.chart.C j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb'')

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
