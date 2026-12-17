import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UntiltIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusHypothesisPersistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.IdealNormOnUnitDisc
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitBallTransitivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BlowupBallShrinking
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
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


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

namespace LogBlowupTower
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {nb : ℕ} {tb : Fin nb → Λ} {j : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogBlowupTower.windowHypotheses_true {F : EquivariantBoundaryVariety Λ K j} {eqv : PointSpace Λ K → Prop} {V : PointSpace Λ K} {T : IdealSheaf Λ K} {r₀ : ℕ}
    (h : WindowHypotheses (p := p) F eqv V T r₀) : WindowHypotheses (p := p) F (fun _ => True) V T r₀ := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, trivial, h5, h6, h7, h8⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogBlowupTower.equivarianceIsPreserved_true (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K tb) : EquivarianceIsPreserved F om (fun _ => True) :=
  fun _ _ _ _ _ _ _ _ _ => trivial

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogBlowupTower.mem_boundaryPoints_of_dominates (F : EquivariantBoundaryVariety Λ K j) {V V' : PointSpace Λ K} (hd : ∀ R ∈ V', ∃ R₀ ∈ V, Dominates R R₀)
    {P : UntiltPoint Vp Λ K tb} (hP : P ∈ boundaryPoints (Vp := Vp) (t := tb) F V') : P ∈ boundaryPoints (Vp := Vp) (t := tb) F V := by
  obtain ⟨⟨h1, h2, ⟨R, hR, hc⟩, h4⟩, h5⟩ := hP
  obtain ⟨R₀, hR₀, hd₀⟩ := hd R hR
  exact ⟨⟨h1, h2, ⟨R₀, hR₀, UntiltFieldNorm.isCenter_of_dominates hc hd₀⟩, h4⟩, h5⟩

end LogBlowupTower

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {nb : ℕ} {tb : Fin nb → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K tb) (eqv : PointSpace Λ K → Prop)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.unitBallEqAfterLogStep_of_constancyPreserved (hBa : ChartAxioms Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (hM : ModelProperties Λ) (hδ : DimAddPDegreeDescendsOnModels p F) (h5 : ConstancyPreservedByTowerLevel F om eqv)
    (hB : UnitBallEqChartBallOne Vp tb F) (hInUnitBallOfConstNormOnBall : InUnitBallOfConstNormOnBall Vp tb F) (hDS : BlowupBallSubsetBallBelowOne Vp tb F) : RadiusTorsorTower.UnitBallEqAfterLogStep F om eqv := by
  intro hAC V V' V'' T I₀ I J mm r₀ D hW hq hTS hV'eq hls hW3 P hP hC0
  obtain ⟨⟨hmI, hmInv, hmMono, hmeq⟩, hsnc''⟩ := hls
  have h5P := fun hP' => h5 hAC V V' T I₀ I J r₀ D hW hq hTS hW3 P hP' hC0
  obtain ⟨hIst, hV'o, hV'inv, hV'snc, -, -, -⟩ := hTS
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have h1 := radiusHypothesisPersists_of_chartAxioms F om (fun _ => True) hBa hV hI hN hM hδ
  have hdV : ∀ R ∈ V'', ∃ R₀ ∈ V', Dominates R R₀ := by
    intro R hR
    have hR' : R ∈ normalizedBlowup V' mm := hmeq ▸ hR
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR'
    exact ⟨R₀, hR₀, hd⟩
  have hP' : P ∈ boundaryPoints (Vp := Vp) (t := tb) F V' := LogBlowupTower.mem_boundaryPoints_of_dominates F hdV hP
  have h5P := h5P hP'
  have hw' := h1 hAC (LogBlowupTower.equivarianceIsPreserved_true F om) V V' T I r₀ (LogBlowupTower.windowHypotheses_true hW) (Or.inl ⟨hIst, hV'o⟩) hV'inv hV'snc
  have hne' : V'.Nonempty := by obtain ⟨R, hR, -⟩ := hP'.1.2.2.1; exact ⟨R, hR⟩
  have hV'var : IsNormalVariety V' := WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM hw' hne'
  have hinv'' : F.G.IsCoveredByHomogeneousCharts V'' := by
    rw [hmeq]; exact (hN.var hV'var hmI).2.2.2 F.G hV'inv hmInv
  have hw'' := h1 hAC (LogBlowupTower.equivarianceIsPreserved_true F om) V' V'' (pullback V T) mm r₀ hw'
    (Or.inr ⟨mm, hmI, hmInv, hmMono, hmeq⟩) hinv'' hsnc''
  obtain ⟨W', hW'm, hV'W'⟩ := hw'.1
  obtain ⟨W'', -, hV''W''⟩ := hw''.1
  have hoo'' : IsOpenSubspace V'' (normalizedBlowup V' mm) := by rw [← hmeq]; exact ⟨subset_rfl, hV''W''.2⟩
  have hsep : SeparatedCenters.IsSeparated V' := SeparatedCenters.isSeparated_of_subset_isNormalVariety hV'var subset_rfl
  have hsub : ∀ R ∈ V', mm R ⊆ R := SeparatedCenters.subset_of_isCoherentIdeal_of_chart_cover V' mm hmI hV'W'.2
  have hcos : IsCosupportedIn V' mm (frameBoundaryIdeal F) := by
    intro R hR x hx
    obtain ⟨A, hA, hRA, hAV⟩ := hV'W'.2 R hR
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := hmI A hA hAV
    have hfmm : f ∈ mm R := by rw [hS R hRA]; exact Submodule.subset_span hfS
    obtain ⟨m, hm⟩ : (mm R ∩ boundaryMonoid (frameBoundaryIdeal F) R).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have h := hfmm
      rw [hmMono R hR, hne] at h
      unfold spanIn at h
      rw [Submodule.span_empty, SetLike.mem_coe, Submodule.mem_bot] at h
      exact hf0 h
    obtain ⟨hxR, n, hn⟩ := hm.2.2.2 hx
    exact ⟨hxR, n, Submodule.span_mono (Set.singleton_subset_iff.2 hm.1) hn⟩
  have iff'' : ∀ Q, InUnitBall (frameBoundaryIdeal F) V'' P Q ↔ InUnitBall (frameBoundaryIdeal F) V' P Q := by
    intro Q
    constructor
    · intro h
      have b1 := (hB hAC V'' W'' hV''W'' hsnc'' P hP Q).1 h
      have b2 := hDS hAC hCy V' V'' mm ⟨W', hW'm, hV'W'⟩ hV'snc hmI hoo'' hsnc'' P hP Q 1 true le_rfl
        (fun h => absurd h (by decide)) b1
      exact (hB hAC V' W' hV'W' hV'snc P hP' Q).2 b2
    · intro h
      exact hInUnitBallOfConstNormOnBall hAC hCy V' V'' mm ⟨W', hW'm, hV'W'⟩ hV'snc hmI hcos hoo'' hsnc'' P hP 1 le_rfl
        (fun Q hb _ => LogBlowupTower.untiltIdealNorm_eq_of_isMonomialIdealAt_of_inUnitBall hsep hsub hmMono ((hB hAC V' W' hV'W' hV'snc P hP' Q).2 hb)) Q
        ((hB hAC V' W' hV'W' hV'snc P hP' Q).1 h)
  exact ⟨fun Q => (iff'' Q).trans (h5P.2.1 Q), fun Q hQ => hC0 Q ((h5P.2.1 Q).1 ((iff'' Q).1 hQ))⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
