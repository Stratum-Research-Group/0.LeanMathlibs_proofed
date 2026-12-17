import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.UntiltCenterPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.SeminormPointCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CentersOfRestrictions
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
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace PullbackSpan
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization (isLocalRing_support exists_isNormalAffineChart_mem_spec eq_of_dominates_of_mem subset_of_isCoherentIdeal seminorm_eq_zero_iff_not_isUnitIn seminorm_nonneg seminorm_le_of_mem_spanIn)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSeminormPointsCoverOfMoveRefinement (seminorm_eq_of_isRestriction isCenter_of_isRestriction isCenter_of_dominates)

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {nt : ℕ} {t : Fin nt → k}
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.PullbackSpan.spanIn_subset {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) : spanIn R T ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R T at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hT hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul c y _ hy =>
    change (c : K) * y ∈ R
    exact R.mul_mem c.2 hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.PullbackSpan.pullback_subset {j : ℕ} (F : EquivariantBoundaryVariety k K j) (R : Subalgebra k K) : pullback F.X F.π R ⊆ R := by
  apply spanIn_subset
  rintro f ⟨R0, hR0, hd, hf⟩
  exact hd.1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.subset_of_isCoherentIdeal F.var F.idl hR0 hf)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.PullbackSpan.pullback_subset_apply_support (hC : UntiltFieldIsValued Vp) {W : PointSpace k K} (hW : IsNormalVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J)
    (Q : UntiltPoint Vp k K t) (hQ : Q.R ∈ W) : pullback W J Q.R ⊆ J Q.R := by
  have := isLocalRing_support hC Q
  obtain ⟨A, hA, hRA, hAW⟩ := exists_isNormalAffineChart_mem_spec hW hQ
  obtain ⟨S, -, -, -, hS⟩ := hJ A hA hAW
  have hsub : {f | ∃ R ∈ W, Dominates Q.R R ∧ f ∈ J R} ⊆ J Q.R := by
    rintro f ⟨R, hR, hd, hf⟩
    have e : Q.R = R := eq_of_dominates_of_mem hW hQ hR ⟨le_rfl, subset_rfl⟩ hd
    rw [e]; exact hf
  rw [hS Q.R hRA] at hsub
  intro f hf
  rw [hS Q.R hRA]
  exact (Submodule.span_le.mpr hsub : _ ≤ _) (show f ∈ Submodule.span Q.R _ from hf)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.PullbackSpan.seminorm_le_untiltIdealNorm {j : ℕ} (F : EquivariantBoundaryVariety k K j) (P : UntiltPoint Vp k K t) {x : Subalgebra k K} (hx : x ∈ F.X)
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P x) {h : K} (hh : h ∈ F.π x) : P.seminorm h ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P := by
  refine le_csSup ⟨1, ?_⟩ ⟨x, hx, c, h, hh, rfl⟩
  rintro t ⟨y, hy, cy, g, hg, rfl⟩
  exact (cy.2 g (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.subset_of_isCoherentIdeal F.var F.idl hy hg)).1

end
end PullbackSpan

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.PullbackSpan
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization (seminorm_eq_zero_iff_not_isUnitIn seminorm_nonneg seminorm_le_of_mem_spanIn)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSeminormPointsCoverOfMoveRefinement (seminorm_eq_of_isRestriction isCenter_of_isRestriction isCenter_of_dominates)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.extensionUniformNormLtOne (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : ExtensionUniformNormLtOne Vp Λ kb := by
  intro red nt t KV _ _ _ j F FV V TD ek hS P hP hPV Q' hres hQ'
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  obtain ⟨-, -, -, hXV, -, hπ, -⟩ := hS
  obtain ⟨-, -, -, hex, -, -, -, -, hpull, -⟩ := TD.clauses
  obtain ⟨⟨hPX, h1P, -, -⟩, hu⟩ := hP
  have hmap : ∀ x ∈ P.R, TD.ι x ∈ Q'.R := fun x hx => by
    have e := hres.2.1
    rw [e] at hx; exact hx
  have hnon : ∀ x ∈ nonUnitsIn P.R, TD.ι x ∈ nonUnitsIn Q'.R := by
    rintro x ⟨hx, hnu⟩
    refine ⟨hmap x hx, fun hu' => ?_⟩
    have h0 : P.seminorm x = 0 := (seminorm_eq_zero_iff_not_isUnitIn hC P hx).2 hnu
    rw [seminorm_eq_of_isRestriction hres] at h0
    exact (seminorm_eq_zero_iff_not_isUnitIn hC Q' (hmap x hx)).1 h0 hu'
  refine ⟨?_, ?_⟩
  · have hPV' : P.R ∈ FV.X := hXV ▸ hPV
    have h1 : (1 : KV) ∈ pullback FV.X FV.π P.R := by
      apply Submodule.subset_span
      refine ⟨P.R, hPV', ⟨le_rfl, subset_rfl⟩, ?_⟩
      rw [hπ]
      exact Submodule.subset_span ⟨P.R, hPX, ⟨le_rfl, subset_rfl⟩, h1P⟩
    have h2 : (1 : TD.Kh) ∈ pullback TD.T.F.X TD.T.F.π Q'.R := by
      rw [hpull Q'.R hQ' P.R hPV' hmap hnon]
      exact Submodule.subset_span ⟨1, h1, map_one _⟩
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.PullbackSpan.pullback_subset_apply_support hC TD.T.F.var TD.T.F.idl Q' hQ' h2
  · have hu0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P := Real.sSup_nonneg (by
      rintro t ⟨_, _, _, f, _, rfl⟩; exact seminorm_nonneg hC P f)
    refine lt_of_le_of_lt (Real.sSup_le ?_ hu0) hu
    rintro t ⟨R'', hR'', c'', f, hf, rfl⟩
    obtain ⟨R₀, hR₀, hm0, hn0⟩ := hex R'' hR''
    have c0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₀ := isCenter_of_isRestriction hres c'' hm0 hn0
    have hfp : f ∈ spanIn R'' (TD.ι '' pullback FV.X FV.π R₀) := by
      rw [← hpull R'' hR'' R₀ hR₀ hm0 hn0]
      exact Submodule.subset_span ⟨R'', hR'', ⟨le_rfl, subset_rfl⟩, hf⟩
    have hT : {h | ∃ R ∈ FV.X, Dominates R₀ R ∧ h ∈ FV.π R} ⊆ P.R := by
      rintro h ⟨R, hR, hd, hh⟩
      rw [hπ] at hh
      exact c0.1 (hd.1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.PullbackSpan.pullback_subset F R hh))
    have hTb : ∀ h ∈ {h | ∃ R ∈ FV.X, Dominates R₀ R ∧ h ∈ FV.π R}, P.seminorm h ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P := by
      rintro h ⟨R, hR, hd, hh⟩
      rw [hπ] at hh
      have hcR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSeminormPointsCoverOfMoveRefinement.isCenter_of_dominates c0 hd
      have hT' : {h' | ∃ x ∈ F.X, Dominates R x ∧ h' ∈ F.π x} ⊆ P.R := by
        rintro h' ⟨x, hx, hdx, hh'⟩; exact hcR.1 (hdx.1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.subset_of_isCoherentIdeal F.var F.idl hx hh'))
      refine seminorm_le_of_mem_spanIn hC P hcR.1 (fun g hg => (hcR.2 g hg).1) hT' hu0 ?_ h hh
      rintro h' ⟨x, hx, hdx, hh'⟩
      exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.PullbackSpan.seminorm_le_untiltIdealNorm F P hx (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSeminormPointsCoverOfMoveRefinement.isCenter_of_dominates hcR hdx) hh'
    have hG : ∀ g ∈ pullback FV.X FV.π R₀, P.seminorm g ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P :=
      fun g hg => seminorm_le_of_mem_spanIn hC P c0.1 (fun g hg => (c0.2 g hg).1) hT hu0 hTb g hg
    have hT2 : TD.ι '' pullback FV.X FV.π R₀ ⊆ Q'.R := by
      rintro _ ⟨g, hg, rfl⟩; exact c''.1 (hm0 g (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.PullbackSpan.pullback_subset FV R₀ hg))
    refine seminorm_le_of_mem_spanIn hC Q' c''.1 (fun g hg => (c''.2 g hg).1) hT2 hu0 ?_ f hfp
    rintro _ ⟨g, hg, rfl⟩
    rw [← seminorm_eq_of_isRestriction hres]; exact hG g hg

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter
