import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.AdmissibleIdealMonomialDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SncLogResolutionReductions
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
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness

namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.LocalMonomialization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.LocalMonomialization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses
open Classical
universe u

namespace MonomialBlowup
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsNoetherianRing Λ] [CharZero Λ] [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ)]
  {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialBlowup.exists_monomialBlowup_isStrictNormalCrossings {mt : ℕ} {tb : Fin mt → Λ} (hTP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase Λ tb) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen Λ tb)
    (hLC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsLogBlowupTransOfGoodOverBase Λ tb) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F tb)
    (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) {s J : IdealSheaf Λ K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J) :
    ∃ s' m : IdealSheaf Λ K, F.IsAdmissibleIdeal F.X s' ∧
    IsCoherentIdeal (blowupLogRegularLocus F s) m ∧ F.G.IsHomogeneousIdeal (blowupLogRegularLocus F s) m ∧ (∀ R ∈ blowupLogRegularLocus F s, IsMonomialIdealAt (frameBoundaryIdeal F) m R) ∧
    IsOpenSubspace (normalizedBlowup (blowupLogRegularLocus F s) m) (normalizedBlowup F.X s') ∧ (∀ R ∈ normalizedBlowup (blowupLogRegularLocus F s) m, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) ∧
    (∀ w ∈ F.normSphere, IsDominatedByMonomials F s J w → ∃ R ∈ normalizedBlowup (blowupLogRegularLocus F s) m, w.IsCentredAt R ∧ IsPrincipalAt (pullback F.X J) R) ∧
    ∀ w ∈ F.normSphere, (∃ R ∈ blowupLogRegularLocus F s, w.IsCentredAt R) → IsDominatedByMonomials F s s' w ∧ IsDominatedByMonomials F s' s w := by
  have hM := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.modelProperties Λ
  have hP := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.valuativePointProperties Λ
  have hN := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.normalizedBlowupProperties Λ
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.chartAxioms Λ
  have hWs : F.IsBlowupModel (normalizedBlowup F.X s) := ⟨s, hs, rfl⟩
  obtain ⟨hWsV, -, hWsM, -, -, hWsU⟩ := hM.var hWs
  have htopX : (⊤ : Subalgebra Λ K) ∈ F.X := VarietyProperties.top_mem_of_isNormalVariety hb F.var
  have hps : pullback F.X F.π ⊤ = F.π ⊤ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.idealSheafProperties Λ).pull_self F.var F.idl htopX
  have h1top : (1 : K) ∈ F.π ⊤ := hps ▸ one_mem_pullback_top F.var F.idl htopX
  have htopW : (⊤ : Subalgebra Λ K) ∈ normalizedBlowup F.X s := ((hWsU ⊤).2 ⟨htopX, h1top⟩).1
  have htopGd : IsLogRegular (pullback F.X F.π) ⊤ := by
    have := F.reg ⊤ htopX h1top
    unfold IsLogRegular at this ⊢; rw [hps]; exact this
  unfold blowupLogRegularLocus
  set G : PointSpace Λ K := {R | R ∈ normalizedBlowup F.X s ∧ IsLogRegular (pullback F.X F.π) R} with hG
  have hpW : ∀ R ∈ normalizedBlowup F.X s, IsLogRegular (pullback F.X F.π) R → IsPrincipalAt (pullback F.X F.π) R ∨ IsSncAt (pullback F.X F.π) R :=
    fun R hR _ => Or.inl (exists_pullback_eq_spanIn_singleton hM hP hπ hWs hR)
  have hGo := (hGO K j F hsc _ hWs).1 hpW
  have hGinv := (hGO K j F hsc _ hWs).2.1 hpW
  have htopG : (⊤ : Subalgebra Λ K) ∈ G := ⟨htopW, htopGd⟩
  have hGV : IsNormalVariety G := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.openSubsetIsVariety Λ K G _ hWsV hGo ⟨⊤, htopG⟩
  have hGgood : ∀ R ∈ G, IsLogRegular (pullback F.X F.π) R := fun R hR => hR.2
  obtain ⟨m₁, hmI, hmM, hmS, -, hmInv⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.toricResolutionOfPrincipalBoundary_of_toricPrincipalization tb hb (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.varietyProperties Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.idealSheafProperties Λ) hM hTP (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.monomialIdealInvariant Λ) K j F hsc _ G hWs hGo
      (fun R hR => ⟨hR.2, exists_pullback_eq_spanIn_singleton hM hP hπ hWs hR.1⟩)
  have hQm : F.IsAdmissibleIdeal G m₁ := ⟨hmI, hmInv hGinv, isCosupportedIn_of_isMonomialIdealAt hGV hmI hmM⟩
  obtain ⟨hQmb, hmbeq⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.extendByClosure_isAdmissibleIdeal Λ K j F _ G m₁ hWs hGo ⟨⊤, htopG⟩ hGinv hQm
  obtain ⟨s₁, d₁, hs₁, -, hnbl₁⟩ := exists_isAdmissibleIdeal_normalizedBlowup_eq hs hQmb
  have hW1 : F.IsBlowupModel (normalizedBlowup F.X s₁) := ⟨s₁, hs₁, rfl⟩
  obtain ⟨hW1V, -, hW1M, -, -, -⟩ := hM.var hW1
  obtain ⟨hres1, hV1o⟩ := hN.res hWsV hQmb.1 hGo
  have hcong1 : normalizedBlowup G m₁ = normalizedBlowup G (extendByClosure G m₁) := hN.congr (fun R hR => (hmbeq R hR).symm)
  have hV1o' : IsOpenSubspace (normalizedBlowup G m₁) (normalizedBlowup F.X s₁) := by rw [hnbl₁, hcong1]; exact hV1o
  have hV1mem : ∀ R', R' ∈ normalizedBlowup G m₁ ↔ R' ∈ normalizedBlowup F.X s₁ ∧ ∃ R ∈ G, Dominates R' R := by
    intro R'; rw [hcong1, hres1, hnbl₁]; rfl
  have htopV1 : (⊤ : Subalgebra Λ K) ∈ normalizedBlowup G m₁ := (hV1mem ⊤).2 ⟨VarietyProperties.top_mem_of_isNormalVariety hb hW1V, ⊤, htopG, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators.dominates_refl _⟩
  have hV1V : IsNormalVariety (normalizedBlowup G m₁) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.openSubsetIsVariety Λ K _ _ hW1V hV1o' ⟨⊤, htopV1⟩
  have hV1inv : F.G.IsCoveredByHomogeneousCharts (normalizedBlowup G m₁) := (hN.var hGV hmI).2.2.2 F.G hGinv (hmInv hGinv)
  have hIQ : F.IsAdmissibleIdeal (normalizedBlowup G m₁) (pullback F.X J) := hM.pullbackIdealQuasiCoherent K j F _ _ J hW1 hV1o' hJ
  have hsnc1 : ∀ R ∈ normalizedBlowup G m₁, IsSncAt (pullback F.X F.π) R := fun R hR => (hmS R hR).1
  obtain ⟨hM1, hM2, -, hM4, hM5⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.monomialHullIsCoherentMonomial Λ K j F _ _ (pullback F.X J) hW1 hV1o' hsnc1 hIQ.1 hIQ.2.2
  have hπQ1 : F.IsAdmissibleIdeal (normalizedBlowup G m₁) (pullback F.X F.π) := hM.pullbackIdealQuasiCoherent K j F _ _ F.π hW1 hV1o' (hM.self F).2
  have hπmono1 : ∀ R ∈ normalizedBlowup G m₁, IsMonomialIdealAt (pullback F.X F.π) (pullback F.X F.π) R := fun R hR =>
    let ⟨_, hg⟩ := (hmS R hR).2
    isMonomialIdealAt_self (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_of_isCoherentIdeal hV1V hπQ1.1 hR) (exists_mem_ne_zero_of_isCoherentIdeal hV1V hπQ1.1 hR) hg
  obtain ⟨m', hm'I, hm'M, hm'S, hm'P, -, -⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.existsSncLogResolution_of_toricPrincipalizationOfGoodOverBase tb hb (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.varietyProperties Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.idealSheafProperties Λ) hM hTP (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.monomialIdealInvariant Λ) K j F hsc _ _ _ hW1 hV1o' hsnc1 hM2 (fun R hR => (hM4 R hR).1)
  have hGS : IsGoodOverBase F.X F.π G := ⟨F.var, F.idl, hGV, fun R hR => hWsM.1 R (hGo.1 hR), hGgood⟩
  obtain ⟨m, hmmI, hmmM, hV2eq⟩ := hLC K F.X F.π G (normalizedBlowup G m₁) (normalizedBlowup (normalizedBlowup G m₁) m') F.p F.p_prime F.p_nonunit
    F.pπ hsc hGS (fun R hR => hpW R hR.1 hR.2) ⟨m₁, hmI, hmM, rfl⟩ ⟨m', hm'I, hm'M, rfl⟩
  have hmmInv : F.G.IsHomogeneousIdeal G m := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.monomialIdealInvariant Λ K j F _ G m hWs hGo hGinv hGgood hmmI hmmM
  have hQmm : F.IsAdmissibleIdeal G m := ⟨hmmI, hmmInv, isCosupportedIn_of_isMonomialIdealAt hGV hmmI hmmM⟩
  obtain ⟨hQmmb, hmmbeq⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.extendByClosure_isAdmissibleIdeal Λ K j F _ G m hWs hGo ⟨⊤, htopG⟩ hGinv hQmm
  obtain ⟨s', d', hs', hpull', hnbl'⟩ := exists_isAdmissibleIdeal_normalizedBlowup_eq hs hQmmb
  have hW2 : F.IsBlowupModel (normalizedBlowup F.X s') := ⟨s', hs', rfl⟩
  obtain ⟨hW2V, -, hW2M, -, -, -⟩ := hM.var hW2
  obtain ⟨hres2, hV2o⟩ := hN.res hWsV hQmmb.1 hGo
  have hcong2 : normalizedBlowup G m = normalizedBlowup G (extendByClosure G m) := hN.congr (fun R hR => (hmmbeq R hR).symm)
  have hV2o' : IsOpenSubspace (normalizedBlowup G m) (normalizedBlowup F.X s') := by rw [hnbl', hcong2]; exact hV2o
  have hV2mem : ∀ R', R' ∈ normalizedBlowup G m ↔ R' ∈ normalizedBlowup F.X s' ∧ ∃ R ∈ G, Dominates R' R := by
    intro R'; rw [hcong2, hres2, hnbl']; rfl
  have htopV2 : (⊤ : Subalgebra Λ K) ∈ normalizedBlowup G m := (hV2mem ⊤).2 ⟨VarietyProperties.top_mem_of_isNormalVariety hb hW2V, ⊤, htopG, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators.dominates_refl _⟩
  have hV2V : IsNormalVariety (normalizedBlowup G m) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.openSubsetIsVariety Λ K _ _ hW2V hV2o' ⟨⊤, htopV2⟩
  have hV21 : ∀ R ∈ normalizedBlowup G m, ∃ R1 ∈ normalizedBlowup G m₁, Dominates R R1 := by
    intro R hR; rw [← hV2eq] at hR
    obtain ⟨R1, hR1, -, -, -, -, -, -, hd⟩ := hR
    exact ⟨R1, hR1, hd⟩
  have hcen : ∀ w ∈ F.normSphere, ∀ R0 ∈ G, w.IsCentredAt R0 →
      ∃ R2, R2 ∈ normalizedBlowup G m ∧ R2 ∈ normalizedBlowup F.X s' ∧ w.IsCentredAt R2 ∧ Dominates R2 R0 := by
    intro w hw R0 hR0G hc0
    obtain ⟨R2, ⟨hR2W, hc2⟩, -⟩ := hM.centre hW2 hw.1
    have hR2W' : R2 ∈ normalizedBlowup (normalizedBlowup F.X s) (extendByClosure G m) := hnbl' ▸ hR2W
    obtain ⟨R0', hR0', -, -, -, -, -, -, hd20⟩ := hR2W'
    have e0 : R0' = R0 := hP.cen_uniq hWsV hR0' hR0G.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates hc2 hd20) hc0
    rw [e0] at hd20
    exact ⟨R2, (hV2mem R2).2 ⟨hR2W, R0, hR0G, hd20⟩, hR2W, hc2, hd20⟩
  refine ⟨s', m, hs', hmmI, hmmInv, hmmM, hV2o', ?_, ?_, ?_⟩
  · intro R hR
    have hR' : R ∈ normalizedBlowup (normalizedBlowup G m₁) m' := hV2eq ▸ hR
    exact ⟨(hm'S R hR').1, hm'P hπmono1 R hR'⟩
  · intro w hw hPS
    obtain ⟨R0, hR0, hR0g, hc0, -⟩ := id hPS
    obtain ⟨R2, hR2V2, hR2W, hc2, hd20⟩ := hcen w hw R0 ⟨hR0, hR0g⟩ hc0
    have hR2' : R2 ∈ normalizedBlowup (normalizedBlowup G m₁) m' := hV2eq ▸ hR2V2
    obtain ⟨R1, hR1V1, hd21⟩ := hV21 R2 hR2V2
    have hc1 : w.IsCentredAt R1 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates hc2 hd21
    obtain ⟨Rg, hRg, hd1g⟩ := ((hV1mem R1).1 hR1V1).2
    have hJQ2 : F.IsAdmissibleIdeal (normalizedBlowup G m) (pullback F.X J) := hM.pullbackIdealQuasiCoherent K j F _ _ J hW2 hV2o' hJ
    obtain ⟨g, hg⟩ := (hm'S R2 hR2').2
    have hgR : g ∈ R2 := (mem_and_ne_zero_of_pullback_eq_spanIn_singleton hV1V hM2 hR1V1 hd21 hg).1
    have hOV1X : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup G m₁) F.X := fun R hR => hW1M.1 R (hV1o'.1 hR)
    have hJg : pullback F.X J R2 ⊆ spanIn R2 {g} := by
      rw [← hg, ← (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.idealSheafProperties Λ).pull_pull F.var hV1V hOV1X (hP.cen_loc hc2) ⟨R1, hR1V1, hd21⟩]
      unfold pullback
      apply spanIn_mono
      rintro f ⟨R, hR, hd, hf⟩
      exact ⟨R, hR, hd, (hM4 R hR).2 hf⟩
    have hOV2X : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup G m) F.X := fun R hR => hW2M.1 R (hV2o'.1 hR)
    have hOV21 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup G m) (normalizedBlowup G m₁) := hV21
    obtain ⟨T, hTf, hTR, ⟨f0, hf0T, _⟩, hT⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal hV2V hJQ2.1 hR2V2
    obtain ⟨⟨f, hfT, hfe⟩, -⟩ := hP.norm (J := pullback F.X J) hV2V hR2V2 hc2 hTf ⟨f0, hf0T⟩ hTR hT
    have hnJ : idealNorm (normalizedBlowup G m) (pullback F.X J) w = idealNorm F.X J w :=
      hP.norm_pull F.var hV2V hOV2X hJ.1 ⟨R2, hR2V2, hc2⟩
    have hfJ : f ∈ pullback F.X J R2 := hT ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_spanIn hfT
    have hvf : w.v f = idealNorm F.X J w := by rw [← hfe, hnJ]
    obtain ⟨⟨g', hg', hge⟩, -⟩ := hP.norm (J := pullback (normalizedBlowup G m₁) (monomialHull (pullback F.X F.π) (pullback F.X J))) hV2V hR2V2
      hc2 (Set.finite_singleton g) (Set.singleton_nonempty g) (Set.singleton_subset_iff.2 hgR) hg
    rw [Set.mem_singleton_iff.1 hg'] at hge
    have hnM : idealNorm (normalizedBlowup G m) (pullback (normalizedBlowup G m₁) (monomialHull (pullback F.X F.π) (pullback F.X J))) w =
        idealNorm (normalizedBlowup G m₁) (monomialHull (pullback F.X F.π) (pullback F.X J)) w :=
      hP.norm_pull hV1V hV2V hOV21 hM2 ⟨R2, hR2V2, hc2⟩
    have hvg : w.v g ≤ idealNorm F.X J w := by
      rw [← hge, hnM]
      exact monomialHull_norm_le hπ hs hJ hw hPS hW1 hV1V hV1o'.1 hR1V1 hc1 ⟨Rg, hRg.1, hd1g⟩ (hsnc1 R1 hR1V1) hM2
        (hM1 R1 hR1V1)
    have hpos : 0 < idealNorm F.X J w := hM.pos (hM.self F).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isOpenSubspace_self F.var) hJ.1 hJ.2.2 hw.1
    have hJf := eq_spanIn_singleton_of_isCentredAt hc2 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_eq_of_isCoherentIdeal hV2V hJQ2.1 hR2V2) hgR hJg hfJ (hvf ▸ hvg) (hvf ▸ hpos)
    exact ⟨R2, hR2V2, hc2, f, hJf⟩
  · rintro w hw ⟨R0, hR0G, hc0⟩
    obtain ⟨R2, hR2V2, hR2W, hc2, hd20⟩ := hcen w hw R0 hR0G hc0
    have hR2' : R2 ∈ normalizedBlowup (normalizedBlowup G m₁) m' := hV2eq ▸ hR2V2
    constructor
    · have hmono0 : IsMonomialIdealAt (pullback F.X F.π) (extendByClosure G m) R0 := by
        unfold IsMonomialIdealAt; rw [hmmbeq R0 hR0G]; exact hmmM R0 hR0G
      exact isDominatedByMonomials_of_pullback_eq_pow_mul hs hs' hQmmb.1 hpull' hR0G.1 hR0G.2 hc0 hmono0
    · obtain ⟨g₀, hg₀⟩ := (hN.var F.var hs.1).2.2.1 R0 hR0G.1
      have hsR2 : pullback F.X s R2 = spanIn R2 {g₀} := by
        apply Set.Subset.antisymm
        · refine le_trans (pullback_subset_spanIn_pullback (eq_of_dominates_of_isBlowupModel hM hP hW2 hR2W) hd20 (exists_dominates_mem_space_of_isBlowupModel hM hWs hR0G.1)) ?_
          rw [hg₀]; exact spanIn_subset_spanIn_of_subset (spanIn_subset_spanIn_of_le hd20.1)
        · have hmem : g₀ ∈ pullback F.X s R2 := pullback_subset_pullback_of_dominates hd20 (hg₀ ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_spanIn (Set.mem_singleton g₀))
          have := spanIn_mono (R := R2) (Set.singleton_subset_iff.2 hmem)
          unfold pullback at this ⊢; rwa [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_spanIn] at this
      have hQs2 := hM.pullbackIdealQuasiCoherent K j F _ _ s hW2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isOpenSubspace_self hW2V) hs
      have hg₀M : g₀ ∈ boundaryMonoid (pullback F.X F.π) R2 := mem_boundaryMonoid_of_eq_spanIn_singleton hW2V hQs2.1 hQs2.2.2 hR2W hsR2
      have hgood2 : IsLogRegular (pullback F.X F.π) R2 := let ⟨C, _⟩ := (hm'S R2 hR2').1; ⟨C⟩
      refine isDominatedByMonomials_of_monomial_generators hs' hs hR2W hgood2 hc2 (T := {g₀}) ?_ ?_ ?_
      · rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hg₀M
      · rw [Finset.coe_singleton, hsR2]
      · rw [Finset.coe_singleton, Set.singleton_subset_iff, hsR2]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_spanIn (Set.mem_singleton g₀)

end MonomialBlowup

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e mt : ℕ} (sb : Fin e → Λ) (tb : Fin mt → Λ) (φ : Λ →+* Λ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.stableExtensionOnTorusFrames : TorusFrameHypotheses.StableExtensionOnTorusFrames Λ p κ red sb tb φ := by
  intro K _ _ _ j F O _ _ _ Vp _ _ _ _ V W hW hVW _ _ _ _
  obtain ⟨s, hs, rfl⟩ := hW
  exact ⟨s, ⟨hs, hs⟩, hVW⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.logRegularStepOnTorusFrames (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (hTP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase Λ tb) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen Λ tb)
    (hLC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsLogBlowupTransOfGoodOverBase Λ tb) : TorusFrameHypotheses.LogRegularStepOnTorusFrames Λ p κ red sb tb φ := by
  intro K _ _ _ j F O _ _ _ Vp hO hπ _ _ _ s J hsQ hJQ
  have hBR := hO.1
  have := hBR.isDomain
  have := hBR.noeth
  have := hBR.charZero
  have : Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ) := ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizationFinite Λ hBR hFN⟩
  obtain ⟨s', m, hs', h⟩ := MonomialBlowup.exists_monomialBlowup_isStrictNormalCrossings hTP hGO hLC F hO.2.2.1 hπ hsQ.1 hJQ.1
  exact ⟨s', m, ⟨hs', hs'⟩, h⟩
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
