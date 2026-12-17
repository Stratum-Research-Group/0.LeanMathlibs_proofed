import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.WittVectorLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ShadowPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.constOnUnitBallOfDominatedByMonomials {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Λ : Type u) [CommRing Λ] (Vp : PerfectCompleteValuation p O) {mt : ℕ} (tt : Fin mt → Λ) (hNV : NormalizedBlowupIsVariety Λ) :
    TorusFrameHypotheses.ConstOnUnitBallOfDominatedByMonomials Λ Vp tt := by
  intro K _ _ _ j F s J m w P hs hJ _ _ _ _ _ hPS hPw _hPV Q hPQ
  classical
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  have hX := BaseRestriction.exists_chart_of_isNormalVariety F.var
  have hsepX : SeparatedCenters.IsSeparated F.X := SeparatedCenters.isSeparated_of_subset_isNormalVariety F.var subset_rfl
  have hsepS : SeparatedCenters.IsSeparated (normalizedBlowup F.X s) := SeparatedCenters.isSeparated_of_subset_isNormalVariety (SeparatedCenters.isNormalVariety_of_isBlowupModel hNV F ⟨s, hs, rfl⟩) subset_rfl
  have hJsub : ∀ R ∈ F.X, J R ⊆ R := SeparatedCenters.subset_of_isCoherentIdeal_of_chart_cover F.X J hJ.1 hX
  obtain ⟨R, hRs, -, hwc, T, hTm, hJT, hTle⟩ := hPS
  have hPR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := ⟨by rw [← hPw.1]; exact hwc.1, fun f hf => by rw [← hPw.2 f]; exact hwc.2 f hf⟩
  obtain ⟨R', hR'V, hsg, -, hmono⟩ := hPQ
  have hR'V' := hR'V
  obtain ⟨R3, hCentreSpec, -, -, -, -, -, -, hd3⟩ := hR'V'
  have e3 : R3 = R := UntiltFieldNorm.eq_of_isCenter_of_isSeparated hCy hsepS P hCentreSpec.1 hRs (UntiltFieldNorm.isCenter_of_dominates hsg.1 hd3) hPR
  rw [e3] at hd3
  have hRs' := hRs
  obtain ⟨RX, hRX, -, -, -, -, -, -, hdX⟩ := hRs'
  have hVX : ∀ R'' ∈ normalizedBlowup (blowupLogRegularLocus F s) m, ∃ R0 ∈ F.X, Dominates R'' R0 := by
    intro R'' h''
    obtain ⟨R4, hTowerStep, -, -, -, -, -, -, hd4⟩ := h''
    obtain ⟨R5, hR5, -, -, -, -, -, -, hd5⟩ := hTowerStep.1
    exact ⟨R5, hR5, BaseRestriction.dominates_trans hd4 hd5⟩
  rw [MonomialNormOnUnitBall.untiltIdealNorm_pullback hCy hsepX hJsub hVX P ⟨R', hR'V, hsg.1⟩,
    MonomialNormOnUnitBall.untiltIdealNorm_pullback hCy hsepX hJsub hVX Q ⟨R', hR'V, hsg.2.1⟩]
  have hQR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R := UntiltFieldNorm.isCenter_of_dominates hsg.2.1 hd3
  have hQX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q RX := UntiltFieldNorm.isCenter_of_dominates hQR hdX
  have hPX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P RX := UntiltFieldNorm.isCenter_of_dominates hPR hdX
  have hTm' : ∀ t ∈ T, t ∈ boundaryMonoid (frameBoundaryIdeal F) R' := fun t ht => MonomialNormOnUnitBall.mem_monomials_of_dominates hCy F P hsg.1 hd3 hRX hdX (hTm ht)
  have hb : ∀ t, ∃ b : O, t ∈ T → b ≠ 0 ∧
      (∃ h : t ∈ P.R, untiltFieldNorm Vp P.ξ (P.η ⟨t, h⟩ - UntiltFieldNorm.wittToUntiltField Vp P.ξ (WittVector.teichmuller p b)) < Vp.v b) ∧
      ∃ h : t ∈ Q.R, untiltFieldNorm Vp Q.ξ (Q.η ⟨t, h⟩ - UntiltFieldNorm.wittToUntiltField Vp Q.ξ (WittVector.teichmuller p b)) < Vp.v b := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨b, h1, h2, h3⟩ := hmono t (hTm' t ht) (hsg.1.1 (hTm' t ht).1) (hsg.2.1.1 (hTm' t ht).1)
      exact ⟨b, fun _ => ⟨h1, ⟨_, h2⟩, _, h3⟩⟩
    · exact ⟨1, fun h => absurd h ht⟩
  choose b hb using hb
  have hvb : ∀ t ∈ T, P.seminorm t ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X J P := by
    intro t ht; rw [PointShadow.untiltIdealNorm_eq_idealNorm hPw, ← hPw.2 t]; exact hTle t ht
  have hPt : ∀ t ∈ T, P.seminorm t = Vp.v (b t) := fun t ht => UntiltFieldNorm.seminorm_eq_of_untiltFieldNorm_sub_lt hCy hN _ (hb t ht).2.1.2
  have hQt : ∀ t ∈ T, Q.seminorm t = P.seminorm t := fun t ht => by
    rw [UntiltFieldNorm.seminorm_eq_of_untiltFieldNorm_sub_lt hCy hN _ (hb t ht).2.2.2, hPt t ht]
  have hTR : (↑T : Set K) ⊆ R := fun t ht => (hTm ht).1
  have bddQ : BddAbove {x | ∃ R ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R ∧ ∃ f ∈ J R, x = Q.seminorm f} := ⟨1, by
    rintro x ⟨R5, hR5, hc5, f, hf, rfl⟩; exact (hc5.2 f (hJsub R5 hR5 hf)).1⟩
  apply le_antisymm
  · refine Real.sSup_le ?_ (MonomialNormOnUnitBall.untiltIdealNorm_nonneg F.X J P)
    rintro x ⟨R5, hR5, hc5, f, hf, rfl⟩
    obtain rfl := UntiltFieldNorm.eq_of_isCenter_of_isSeparated hCy hsepX Q hR5 hRX hc5 hQX
    have hfT : f ∈ spanIn R ↑T := hJT (Submodule.subset_span ⟨R5, hR5, hdX, hf⟩)
    exact MonomialNormOnUnitBall.v_le_of_mem_span hCy hQR hTR (MonomialNormOnUnitBall.untiltIdealNorm_nonneg F.X J P)
      (fun t ht => (hQt t ht).le.trans (hvb t ht)) hfT
  · obtain ⟨Ch, hCh, hRXCh, hChX⟩ := hX RX hRX
    obtain ⟨S, hSf, -, ⟨f0, hf0S, -⟩, hJS⟩ := hJ.1 Ch hCh hChX
    have hJRX := hJS RX hRXCh
    have hSRX : S ⊆ RX := fun x hx => hJsub RX hRX (by rw [hJRX]; exact Submodule.subset_span hx)
    obtain ⟨g, hgS, hgmax⟩ := hSf.toFinset.exists_max_image (fun x => P.seminorm x) ⟨f0, by simpa using hf0S⟩
    have hgS' : g ∈ S := by simpa using hgS
    have hupP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X J P ≤ P.seminorm g := by
      refine Real.sSup_le ?_ (valuation_nonneg P g)
      rintro x ⟨R5, hR5, hc5, f, hf, rfl⟩
      obtain rfl := UntiltFieldNorm.eq_of_isCenter_of_isSeparated hCy hsepX P hR5 hRX hc5 hPX
      rw [hJRX] at hf
      exact MonomialNormOnUnitBall.v_le_of_mem_span hCy hPX hSRX (valuation_nonneg P g) (fun x hx => hgmax x (by simpa using hx)) hf
    have hgJ : g ∈ J RX := by rw [hJRX]; exact Submodule.subset_span hgS'
    have hQg : Q.seminorm g ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X J Q := le_csSup bddQ ⟨RX, hRX, hQX, g, hgJ, rfl⟩
    suffices hPQg : P.seminorm g ≤ Q.seminorm g by linarith
    have hgT : g ∈ spanIn R ↑T := hJT (Submodule.subset_span ⟨RX, hRX, hdX, hgJ⟩)
    obtain ⟨a, -, ha⟩ := Submodule.mem_span_finset.1 hgT
    simp only [Subalgebra.smul_def, smul_eq_mul] at ha
    have hRP : R ≤ P.R := hPR.1
    have hRQ : R ≤ Q.R := hQR.1
    have hR'R : R ≤ R' := hd3.1
    have hgP : g ∈ P.R := hRP (hJT (Submodule.subset_span ⟨RX, hRX, hdX, hgJ⟩) |> fun h =>
      SeparatedCenters.mem_of_mem_spanIn hTR h)
    have hgQ : g ∈ Q.R := hRQ (SeparatedCenters.mem_of_mem_spanIn hTR hgT)
    have hα : ∀ t, ∃ α : WittVector p O, UntiltFieldNorm.wittToUntiltField Vp P.ξ α = P.η (MonomialNormOnUnitBall.toSupport P (a t)) :=
      fun t => MonomialNormOnUnitBall.exists_wittVector_lift_of_le_one hCy P (hRP (a t).2) (hPR.2 _ (a t).2).1
    choose α hα using hα
    have key := MonomialNormOnUnitBall.norm_le_norm_of_sum_teichmuller_approx hCy hN P.dist Q.dist T α b (fun t => P.η (MonomialNormOnUnitBall.toSupport P t))
      (fun t => Q.η (MonomialNormOnUnitBall.toSupport Q (a t))) (fun t => Q.η (MonomialNormOnUnitBall.toSupport Q t)) (P.η (MonomialNormOnUnitBall.toSupport P g))
      (Q.η (MonomialNormOnUnitBall.toSupport Q g)) (fun t ht => (hb t ht).1)
      (fun t ht => by
        have h1 : (Vp.v (b t) : ℝ) ≤ untiltFieldNorm Vp P.ξ (P.η (MonomialNormOnUnitBall.toSupport P g)) := by
          rw [← MonomialNormOnUnitBall.seminorm_eq_untiltFieldNorm_eval P hgP, ← hPt t ht]; exact (hvb t ht).trans hupP
        exact_mod_cast h1)
      (fun t ht => by
        obtain ⟨h, h1⟩ := (hb t ht).2.1
        show untiltFieldNorm Vp P.ξ (P.η (MonomialNormOnUnitBall.toSupport P t) - _) < _
        rw [MonomialNormOnUnitBall.toSupport_eq_mk h]; exact_mod_cast h1)
      (fun t ht => by
        obtain ⟨h, h1⟩ := (hb t ht).2.2
        show untiltFieldNorm Vp Q.ξ (Q.η (MonomialNormOnUnitBall.toSupport Q t) - _) < _
        rw [MonomialNormOnUnitBall.toSupport_eq_mk h]; exact_mod_cast h1)
      (fun t _ => by
        have h := hsg.2.2 (a t : K) (hRP (a t).2) (hRQ (a t).2) (hR'R (a t).2) (α t)
          (by rw [← MonomialNormOnUnitBall.toSupport_eq_mk (hRP (a t).2)]; exact hα t)
        show untiltFieldNorm Vp Q.ξ (Q.η (MonomialNormOnUnitBall.toSupport Q (a t)) - _) < _
        rw [MonomialNormOnUnitBall.toSupport_eq_mk (hRQ (a t).2)]; exact h)
      (by
        rw [← ha, MonomialNormOnUnitBall.eta_sum_mul P T (fun t => (a t : K)) (fun t ht => ⟨hRP (hTR ht), hRP (a t).2⟩)]
        exact Finset.sum_congr rfl fun t _ => by rw [hα t])
      (by rw [← ha, MonomialNormOnUnitBall.eta_sum_mul Q T (fun t => (a t : K)) (fun t ht => ⟨hRQ (hTR ht), hRQ (a t).2⟩)])
    rw [MonomialNormOnUnitBall.seminorm_eq_untiltFieldNorm_eval P hgP, MonomialNormOnUnitBall.seminorm_eq_untiltFieldNorm_eval Q hgQ]
    exact_mod_cast key

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
