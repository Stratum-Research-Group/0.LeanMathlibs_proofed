import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.PointOverChartPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace CenterOverChart

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CenterOverChart.le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CenterOverChart.isOpenSubspace_self {W : PointSpace k K} (hW : IsNormalVariety W) : IsOpenSubspace W W := by
  obtain ⟨⟨s, -, -, hch, hWs⟩, -⟩ := hW
  refine ⟨subset_rfl, fun R hR => ?_⟩
  have hR' := hR
  rw [hWs, Set.mem_iUnion₂] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  refine ⟨A, hch A hA, hRA, ?_⟩
  rw [hWs]
  exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CenterOverChart.exists_mul_eq_of_mem_spanIn_spanIn {R R' : Subalgebra k K} (hle : R ≤ R') {g x : K}
    (hx : x ∈ spanIn R' (spanIn R {g})) : ∃ a ∈ R', x = a * g := by
  have hsub : spanIn R' (spanIn R {g}) ⊆ spanIn R' {g} := by
    intro y hy
    have hspan : Submodule.span R' (spanIn R {g}) ≤ Submodule.span R' {g} := by
      rw [Submodule.span_le]
      intro z hz
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have hr : (r • g : K) = (⟨(r : K), hle r.2⟩ : R') • g := rfl
      rw [SetLike.mem_coe, hr]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    exact hspan hy
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hsub hx)
  exact ⟨a, a.2, ha.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CenterOverChart.one_mem_spanIn_of_isUnitIn {R : Subalgebra k K} {g : K} (hg : IsUnitIn R g) : (1 : K) ∈ spanIn R {g} := by
  have h : ((⟨g⁻¹, hg.2.2⟩ : R) • g : K) = 1 := by
    show g⁻¹ * g = 1
    exact inv_mul_cancel₀ hg.2.1
  rw [← h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

end CenterOverChart

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CenterOverChart in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.pointsOverDoubleChartAreCentred {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] :
    PointsOverDoubleChartAreCentred Vp Λ := by
  intro mt t Kh kb Kb _ _ _ _ _ _ jj T D hD P' hP'
  have hB := chartAxioms_of_isNoetherianRing Λ
  have hG := gradingProperties_of_chartAxioms Λ hB
  have hV := varietyProperties_of_gradingProperties Λ hB hG
  have hI : IdealSheafProperties Λ := idealSheafProperties_of_varietyProperties hB hG hV
  obtain ⟨hRchart, hsub, hpull⟩ := T.chR D hD
  obtain ⟨⟨hPX, h1, ⟨R, hRs, hcen⟩, hlt⟩, -⟩ := hP'
  have hvar := T.F.var
  have hidl := T.F.idl
  have hRX : R ∈ T.F.X := hsub hRs
  have hDR : D.R ≤ R := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CenterOverChart.le_of_mem_spec hRs
  have hπR : T.F.π R = spanIn R {((D.πR : D.R) : Kh)} := by
    rw [← hpull R hRs, hI.pull_self hvar hidl hRX]
  have hmemR : ((D.πR : D.R) : Kh) ∈ R := hDR D.πR.2
  refine ⟨fun x => hcen.1 (hDR x.2), fun x => (hcen.2 _ (hDR x.2)).1, ?_, ?_⟩
  · have hgen := hI.gen hvar hidl hRX hPX hcen.1
    rw [hπR] at hgen
    have h1' := h1
    rw [hgen] at h1'
    obtain ⟨a, ha, hae⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CenterOverChart.exists_mul_eq_of_mem_spanIn_spanIn hcen.1 h1'
    have hmemP : ((D.πR : D.R) : Kh) ∈ P'.R := hcen.1 hmemR
    have hne : ((D.πR : D.R) : Kh) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hae; exact one_ne_zero hae
    have hU : IsUnitIn P'.R ((D.πR : D.R) : Kh) := by
      refine ⟨hmemP, hne, ?_⟩
      have hinv : ((D.πR : D.R) : Kh)⁻¹ = a := by
        rw [eq_comm, ← mul_inv_cancel_right₀ hne a, ← hae, one_mul]
      rw [hinv]; exact ha
    have hη : P'.η ⟨_, hmemP⟩ ≠ 0 := fun h => ((P'.ker ⟨_, hmemP⟩).mp h) hU
    have hn := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp P'.ξ P'.dist).2.2.2.2.1 (P'.η ⟨_, hmemP⟩)
    rw [UntiltPoint.seminorm, dif_pos hmemP]
    have hne' : untiltFieldNorm Vp P'.ξ (P'.η ⟨_, hmemP⟩) ≠ 0 := fun h => hη (hn.mp h)
    exact_mod_cast pos_iff_ne_zero.mpr hne'
  · by_contra hge
    have hUR : IsUnitIn R ((D.πR : D.R) : Kh) := by
      by_contra hn
      exact hge ((hcen.2 _ hmemR).2.mpr hn)
    have h1R : (1 : Kh) ∈ T.F.π R := by rw [hπR]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CenterOverChart.one_mem_spanIn_of_isUnitIn hUR
    have hv1 : 1 ≤ P'.seminorm 1 := by
      by_contra hlt1
      exact ((hcen.2 1 R.one_mem).2.mp (lt_of_not_ge hlt1)) ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
    have hopen := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CenterOverChart.isOpenSubspace_self hvar
    have hbdd : BddAbove {t | ∃ R ∈ T.F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P' R ∧ ∃ f ∈ T.F.π R, t = P'.seminorm f} := by
      refine ⟨1, ?_⟩
      rintro t ⟨R', hR'X, hcen', f, hf, rfl⟩
      exact (hcen'.2 f ((hI.at_pt hopen hidl hR'X).1 hf)).1
    have hle : P'.seminorm 1 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm T.F.X T.F.π P' := le_csSup hbdd ⟨R, hRX, hcen, 1, h1R, rfl⟩
    linarith

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
