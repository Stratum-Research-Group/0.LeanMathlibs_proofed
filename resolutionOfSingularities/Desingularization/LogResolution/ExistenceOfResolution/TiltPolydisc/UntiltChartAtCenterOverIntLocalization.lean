import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistenceOfChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.ChartDataOfChart
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.UntiltChartSurjection
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.ZariskiChartAtCenter
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.NormalizedBlowupPullback
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLogCoordinateConditions
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ZariskiChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FrameOfOpenConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartAtCenterOverIntLocalization
section
open IsLocalRing
universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltChartAtCenter_of_isLocalization_int (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (M : Submonoid ℤ) [IsLocalization M Λ] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Λ) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties Λ) (hFO : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.FrameOfOpenTrivialGrading Λ)
    (hFT3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsChartWithRegularLogCoordsByChar Λ) (hLL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsLogLiftRefiningChart Λ) (hRank : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrdegAddOneEqChartRank Λ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation V Λ kb := by
  classical
  intro _ K Kb _ _ _ _ _ _ jj F Fb red D T Tb hι _ hft hch hX _ _ _ _ hπ _ hMP P R hcen hsnc h1
  haveI : IsNoetherianRing Λ := IsLocalization.isNoetherianRing M Λ inferInstance
  have hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing Λ
  have hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties Λ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.gradingProperties_of_chartAxioms (k := Λ) hB
  have hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.varietyProperties_of_gradingProperties (k := Λ) hB hG
  have hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealSheafProperties_of_varietyProperties (k := Λ) hB hG hV
  obtain ⟨hTR, -, hT0, -, ⟨m0, cc, hcc, hccR⟩, -⟩ := hMP
  have hm0 : ((D.πR : D.R) : K) ^ m0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn D.R (T : Set K) := by
    rw [hcc]
    refine Submodule.sum_mem _ fun f _ => ?_
    have := Submodule.smul_mem (Submodule.span D.R (T : Set K)) (⟨cc f, hccR f⟩ : D.R)
      (Submodule.subset_span f.2)
    rwa [Subalgebra.smul_def] at this
  have hRW := hcen.1
  obtain ⟨f₀, hf₀T, hf₀0, hRB, π', c, L, hcn, hRc, -, hcompat, hFTΦ, hπc, hπ'R, hregR, hloc, hmem, hm, hli⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.exists_zariskiChart_at_center M hN hM hFO hFT3 hLL hRank F D T hι hft hch hX hπ hTR hT0 m0 hm0 R hRW hsnc h1
  haveI := hregR
  obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := id hRW
  have hDR : D.R ≤ R := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.le_of_mem_spec hB hR0).trans hdom.1
  have hGen : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsGeneratedOn D.R (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (T : Set K)) (T : Set K) := ⟨fun f hf => hTR f hf, fun _ _ => rfl⟩
  have hBch : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.R (T : Set K) f₀) := (hN.blc_chart hch T.finite_toSet).1
  have hBW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.R (T : Set K) f₀) ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (T : Set K)) := fun R' hR' =>
    ((hN.charts (hV.spec_var hch) subset_rfl hGen).2 ⟨f₀, hf₀T, hf₀0, hR'⟩).1
  have hπR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((D.πR : D.R) : K)} := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.pullback_eq_on_normalized_blowup hB hI F.var F.idl hX hπ hRW
  have hcpi : π' R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((c.σ (∏ l, c.C.coord l ^ c.C.α l) : c.A) : K)} := c.pi R hRc
  have hπA : ((c.σ (∏ l, c.C.coord l ^ c.C.α l) : c.A) : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((D.πR : D.R) : K)} := by
    rw [← hπc R hRc, hcpi]; exact Submodule.subset_span rfl
  have hπA' : ((D.πR : D.R) : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((c.σ (∏ l, c.C.coord l ^ c.C.α l) : c.A) : K)} := by
    rw [← hcpi, hπc R hRc]; exact Submodule.subset_span rfl
  have h1' : (1 : K) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((D.πR : D.R) : K)} := by rw [← hπR]; exact h1
  have hpR : ((p : ℕ) : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((D.πR : D.R) : K)} := by
    have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι (D.C.equation p) = 0 := by
      rw [← RingHom.mem_ker, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection_ker]; exact Ideal.subset_span rfl
    have e : ((p : ℕ) : K) = ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι D.C.g : D.R) : K) * ((D.πR : D.R) : K) := by
      have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι ((p : ℕ) : D.S) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι (∏ i, D.C.coord i ^ D.C.α i) * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι D.C.g := by
        rw [← map_mul, ← sub_eq_zero, ← map_sub]; exact h0
      rw [map_natCast, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection_boundaryMonomial] at e1
      have := congrArg (fun z : D.R => (z : K)) e1
      simp only [SubringClass.coe_natCast, MulMemClass.coe_mul] at this
      rw [this, mul_comm]
    rw [e]
    have := Submodule.smul_mem (Submodule.span R ({((D.πR : D.R) : K)} : Set K))
      (⟨_, hDR (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι D.C.g).2⟩ : R) (Submodule.subset_span rfl)
    rwa [Subalgebra.smul_def] at this
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.exists_untiltChartData_of_chart M D hι hft hch T hTR m0 hm0 R f₀ hf₀T hf₀0 hRB hBW hBch hDR c.n c.S c.C c.A c.chart c.sub c.σ c.surj
    c.ker L hcn hRc hcompat hFTΦ hπA hπA' h1' hpR hmem hm hli

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartAtCenterOverIntLocalization
