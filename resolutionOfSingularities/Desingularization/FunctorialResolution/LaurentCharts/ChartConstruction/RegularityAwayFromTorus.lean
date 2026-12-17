import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.RadicalCuts
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartConstruction
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.FiniteGeneration
import Desingularization.FunctorialResolution.SquareRootCovers.LocalizedRadicands
import Desingularization.FunctorialResolution.SquareRootCovers.RegularityOfRootCharts
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.RegularityAwayFromTorus
universe u

section

open AddMonoidAlgebra

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.regular_off_pi_of_goodOff {K : Type u} [Field K] {k' : Type u} [Field k'] [Algebra k' K] {r : ℕ} {A : Type u}
    [CommRing A] [Algebra A K] (d : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum K k' r) (Sj : Ideal A) (hl : ∀ D, d.boundaryEquation D ≠ 0) (hF : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsFractionSubalgebra d.baseAlgebra)
    (hπ'Y : (single d.baseUniformizerDegree d.baseUniformizerCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ d.laurentChart) (hrad : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.PiGeneratesBoundaryRadical d.laurentChart Sj d.baseUniformizerCoeff d.baseUniformizerDegree)
    (hG : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.RegularOffCenter d.baseAlgebra d.boundaryEquation Sj) : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.LaurentChartRegularOffUniformizer d := by
  refine ⟨hπ'Y, fun P _ _ hπ' => ?_⟩
  have hS := hG.2
  refine hS.elim fun hS' hS2 => hS2.elim fun hlO hgood => ?_
  have hne : ∃ a, ∃ ha : a ∈ Sj, (⟨_, hS' a ha⟩ : d.baseAlgebra) ∉ P.comap (_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToRootChart d.baseAlgebra d.boundaryEquation) := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    refine hπ' (‹P.IsPrime›.mem_of_pow_mem (hrad.2.choose) ?_)
    have hspan := hrad.2.choose_spec
    have key : ∀ v (hv : v ∈ Submodule.span d.laurentChart
        ((fun s => (single 0 (algebraMap A K s) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (Sj : Set A))),
        ∃ hvY : v ∈ d.laurentChart, (⟨v, hvY⟩ : d.laurentChart) ∈ P := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨s, hs, rfl⟩ := hx
        exact ⟨_root_.Desingularization.FunctorialResolution.SquareRootCovers.single_zero_mem_rootChart d.baseAlgebra d.boundaryEquation ⟨_, hS' s hs⟩, hcon s hs⟩
      | zero => exact ⟨d.laurentChart.zero_mem, P.zero_mem⟩
      | add x y _ _ hx hy =>
        obtain ⟨hxY, hxP⟩ := hx
        obtain ⟨hyY, hyP⟩ := hy
        exact ⟨d.laurentChart.add_mem hxY hyY, P.add_mem hxP hyP⟩
      | smul c x _ hx =>
        obtain ⟨hxY, hxP⟩ := hx
        refine ⟨by rw [Subalgebra.smul_def]; exact d.laurentChart.mul_mem c.2 hxY, ?_⟩
        have e : (⟨c • x, by rw [Subalgebra.smul_def]; exact d.laurentChart.mul_mem c.2 hxY⟩ : d.laurentChart) = c * ⟨x, hxY⟩ :=
          Subtype.ext (Subalgebra.smul_def c x)
        rw [e]
        exact P.mul_mem_left c hxP
    obtain ⟨hvY, hvP⟩ := key _ hspan
    have e : (⟨_, hvY⟩ : d.laurentChart) = (⟨_, hπ'Y⟩ : d.laurentChart) ^ hrad.2.choose := Subtype.ext (by simp)
    rw [← e]
    exact hvP
  have hreg := hgood (P.comap (_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToRootChart d.baseAlgebra d.boundaryEquation)) hne
  haveI := hreg.1
  refine hreg.2.elim fun m hm => hm.elim fun z hz => ?_
  exact _root_.Desingularization.FunctorialResolution.SquareRootCovers.isRegularLocalRing_rootChart_localization hl hlO hF P (P.comap (_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToRootChart d.baseAlgebra d.boundaryEquation)) rfl m z hz.1 hz.2.1 hz.2.2

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.constructed_charts_regular_off_pi : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.LaurentChartRegularOfConstruction.{u} := by
  intro k _ _ p _ _ s j R W w G C La Ls Lb Le N e _ mc gens par dat hB i hi
  letI := G.isDomain
  have hC := hB.2.2.2.2.2.1 i hi
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.regular_off_pi_of_goodOff (dat i) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) hC.2.2.1 hC.2.2.2.2.2.2.2.2.1
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.RegularityAwayFromTorus
