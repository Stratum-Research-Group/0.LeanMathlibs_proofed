import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TorusFrameHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorPullUp
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CenterOfLyingOver
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormPullToExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PullToExtensionAdmissibility
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.IdealNormMonotonicity end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.IdealNormMonotonicity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

namespace FrameSelfLift
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.IdealNormMonotonicity
end FrameSelfLift
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.IdealNormMonotonicity

section
variable (Λ : Type u) [CommRing Λ] [IsDomain Λ] [IsNoetherianRing Λ] [CharZero Λ] [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.pullToExtensionIsAdmissible : TorusFrameHypotheses.PullToExtensionIsAdmissible Λ := by
  intro K K₂ _ _ _ _ _ _ _ _ j F F₂ T r₀ J hRadiusTorsor _ hr hJ
  have hV := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.varietyProperties Λ
  have hI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.idealSheafProperties Λ
  have hM := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.modelProperties Λ
  have hXv : IsNormalVariety F.X := (hM.var (hM.self F).1).1
  have hX2v : IsNormalVariety F₂.X := (hM.var (hM.self F₂).1).1
  have hX2o : IsOpenSubspace F₂.X F₂.X := ⟨subset_rfl, fun R hR => hV.pt hX2v hR⟩
  have hpt : ∀ R' ∈ F₂.X, ∃ R₀ ∈ F.X, Dominates (comapBase (K := K) R') R₀ ∧
      pullToExtension F.X J R' = spanIn R' ((algebraMap K K₂) '' J R₀) := by
    intro R' hR'
    obtain ⟨A, m₁, m₂, hD, R₀, hR₀, hd, e⟩ := UntiltRestriction.exists_dominated_point_pullToExtension_eq_spanIn hRadiusTorsor J hR'
    exact ⟨R₀, hD.2.2.1 hR₀, hd, e⟩
  refine ⟨⟨hI.loc fun R' hR' => ?_, hI.inv_loc fun R' hR' => ?_, fun R' hR' => ?_⟩,
    fun S hS ⟨R₀, hR₀, hSR₀⟩ => ?_⟩
  · obtain ⟨B, S, h1, -, h3, h4, -, h6⟩ := UntiltRestriction.exists_homogeneous_chart_isGeneratedOn_pullToExtension hRadiusTorsor hr hJ.1 hJ.2.1 hR'
    exact ⟨B, S, h1, h3, h4, h6⟩
  · obtain ⟨B, S, h1, h2, h3, h4, h5, -⟩ := UntiltRestriction.exists_homogeneous_chart_isGeneratedOn_pullToExtension hRadiusTorsor hr hJ.1 hJ.2.1 hR'
    exact ⟨B, S, h1, h2, h3, h4, h5⟩
  · apply spanIn_subset_radicalIn
    rintro f ⟨R, hR, hdR, hf⟩
    rw [hRadiusTorsor.2.2.2.1 R hR] at hf
    refine spanIn_subset_radicalIn ?_ (spanIn_subset_spanIn_of_le hdR.1 _ hf)
    rintro _ ⟨g, ⟨R₀, hR₀, hd, hg⟩, rfl⟩
    obtain ⟨hgR₀, n, hn⟩ := hJ.2.2 R₀ hR₀ hg
    have hd' : Dominates (comapBase (K := K) R') R₀ := TorusFrameDescent.dominates_trans (TorusFrameDescent.dominates_comapBase hdR) hd
    refine ⟨hd'.1 hgR₀, n, ?_⟩
    have h1 : (algebraMap K K₂) (g ^ n) ∈ spanIn R' ((algebraMap K K₂) '' spanIn R₀ (J R₀)) :=
      TorusFrameDescent.subset_spanIn R' _ ⟨g ^ n, hn, rfl⟩
    rw [TorusFrameDescent.spanIn_image_spanIn R' hd'.1, map_pow] at h1
    unfold pullToExtension
    rw [TorusFrameDescent.spanIn_spanIn]
    have hsub : J R₀ ⊆ {f | ∃ R ∈ F.X, Dominates (comapBase (K := K) R') R ∧ f ∈ J R} :=
      fun x hx => ⟨R₀, hR₀, hd', hx⟩
    exact Submodule.span_mono (Set.image_mono hsub) h1
  · obtain ⟨R₁, hR₁, hd, -⟩ := hpt R₀ hR₀
    exact TorusFrameDescent.pullback_pullToExtension hV hI hXv hX2v hR₀ hS hSR₀ (TorusFrameDescent.isLocalSubalgebra_comapBase hS)
      (TorusFrameDescent.isLocalSubalgebra_comapBase (TowerBlowupStep.isLocalSubalgebra_of_isOpenSubspace hX2o hR₀)) hR₁ hd

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.existsBoundaryPowLeOnRadiusTorsor {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) {mt : ℕ} (tb : Fin mt → Λ) : TorusFrameHypotheses.ExistsBoundaryPowLeOnRadiusTorsor Λ Vp tb := by
  intro K K₂ _ _ _ _ _ _ _ _ j F F₂ T r₀ J hRadiusTorsor _ _ hJ
  have hV := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.varietyProperties Λ
  have hI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.idealSheafProperties Λ
  have hM := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.modelProperties Λ
  have hPt := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.valuativePointProperties Λ
  have hXv : IsNormalVariety F.X := (hM.var (hM.self F).1).1
  have hXo : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => hV.pt hXv hR⟩
  have hX2v : IsNormalVariety F₂.X := (hM.var (hM.self F₂).1).1
  have hX2o : IsOpenSubspace F₂.X F₂.X := ⟨subset_rfl, fun R hR => hV.pt hX2v hR⟩
  have hπ' : IsCoherentIdeal F.X (pullback F.X F.π) := (hM.var (hM.self F).1).2.2.2.1.1
  obtain ⟨M₀, hM₀⟩ := hI.pow_le hXv hJ.1 hπ' hJ.2.2
  refine ⟨M₀, fun W V hW hVW P hP => ?_⟩
  obtain ⟨w₂, hw₂⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm Λ tb K₂ p O Vp (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P
  let w : LocalSeminorm Λ K := ToricExtensionTube.restrict w₂
  have hres : w₂.RestrictsTo w := ⟨rfl, fun _ => rfl⟩
  have hlie2 : ∀ R' ∈ F₂.X, IsLocalSubalgebra R' ∧ ∃ R ∈ F.X, Dominates (comapBase (K := K) R') R := by
    intro R' hR'
    obtain ⟨A, m₁, m₂, hD, R₀, hR₀, hd, -⟩ := UntiltRestriction.exists_dominated_point_pullToExtension_eq_spanIn hRadiusTorsor J hR'
    exact ⟨TowerBlowupStep.isLocalSubalgebra_of_isOpenSubspace hX2o hR', R₀, hD.2.2.1 hR₀, hd⟩
  have hWover : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W F₂.X := (hM.var hW).2.2.1.1
  have hlieV : ∀ R' ∈ V, IsLocalSubalgebra R' ∧ ∃ R ∈ F.X, Dominates (comapBase (K := K) R') R := by
    intro R' hR'
    obtain ⟨R₂, hR₂, hd⟩ := hWover R' (hVW.1 hR')
    obtain ⟨R₀, hR₀, hd0⟩ := (hlie2 R₂ hR₂).2
    exact ⟨TowerBlowupStep.isLocalSubalgebra_of_isOpenSubspace hVW hR', R₀, hR₀, TorusFrameDescent.dominates_trans (TorusFrameDescent.dominates_comapBase hd) hd0⟩
  obtain ⟨R, hRV, hcR⟩ := hP.1.2.2.1
  have hcw : w₂.IsCentredAt R := (TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hw₂ R).1 hcR
  obtain ⟨R₂, hR₂, hd₂⟩ := hWover R (hVW.1 hRV)
  have hc2 : w₂.IsCentredAt R₂ := TorusFrameDescent.isCentredAt_of_dominates hcw hd₂
  obtain ⟨R₀, hR₀, hd0⟩ := (hlie2 R₂ hR₂).2
  have hc0 : w.IsCentredAt R₀ := TorusFrameDescent.isCentredAt_of_dominates (TorusFrameDescent.isCentredAt_comapBase_of_restrictsTo hres hc2) hd0
  have e : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F₂.X F₂.π P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F₂.X (pullToExtension F.X (pullback F.X F.π)) P := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
    congr 1
    ext t
    constructor
    · rintro ⟨R, hR, hc, f, hf, rfl⟩
      exact ⟨R, hR, hc, f, by rwa [← hRadiusTorsor.2.2.2.1 R hR], rfl⟩
    · rintro ⟨R, hR, hc, f, hf, rfl⟩
      exact ⟨R, hR, hc, f, by rwa [hRadiusTorsor.2.2.2.1 R hR], rfl⟩
  rw [e, TorusFrameHypotheses.untiltIdealNorm_eq_idealNorm_of_liesOver hw₂, TorusFrameHypotheses.untiltIdealNorm_eq_idealNorm_of_liesOver hw₂,
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.idealNormPullToExtension Λ K K₂ F.X V J w₂ w hXv hJ.1 hlieV ⟨R, hRV, hcw⟩ hres,
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.idealNormPullToExtension Λ K K₂ F.X F₂.X (pullback F.X F.π) w₂ w hXv hπ' hlie2 ⟨R₂, hR₂, hc2⟩ hres,
    ← (hPt.norm_ops hXv hπ' hπ' ⟨R₀, hR₀, hc0⟩).2.2.1 M₀]
  exact idealNorm_mono hXo hJ.1 (hM₀ M₀ le_rfl) w

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
