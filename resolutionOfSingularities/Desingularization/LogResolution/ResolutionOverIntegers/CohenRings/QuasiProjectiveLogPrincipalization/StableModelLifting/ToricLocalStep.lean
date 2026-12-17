import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.MonomialHullNorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NonSimplicialStratumRemoval
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarSubdivisionMultiplicity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogResolutionOfToricResolution
import Desingularization.CommutativeAlgebra.NonzeroBoxPoint
import Desingularization.CommutativeAlgebra.StarSubdivisionIndex
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.LocalSncPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness

namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.LocalMonomialization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.LocalMonomialization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.LocalMonomialization
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.localStep_of_toric_of_principalBoundary {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ)]
    {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {mm : ℕ} {tt : Fin mm → Λ} (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricClosingProperties Λ tt)
    (F : EquivariantBoundaryVariety Λ K 0) (hsc : BoundaryContainsParameters F tt) (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExistsLocalSncPrincipalization F := by
  intro hGX s J hJ
  have hM := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.modelProperties Λ
  have hP := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.valuativePointProperties Λ
  have hN := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.normalizedBlowupProperties Λ
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.chartAxioms Λ
  have hWs : F.IsBlowupModel (normalizedBlowup F.X s.1) := ⟨s.1, s.2, rfl⟩
  obtain ⟨hWsV, -, -, -, -, hWsU⟩ := hM.var hWs
  have htopX : (⊤ : Subalgebra Λ K) ∈ F.X := VarietyProperties.top_mem_of_isNormalVariety hb F.var
  have hps : pullback F.X F.π ⊤ = F.π ⊤ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.idealSheafProperties Λ).pull_self F.var F.idl htopX
  have h1top : (1 : K) ∈ F.π ⊤ := hps ▸ one_mem_pullback_top F.var F.idl htopX
  have htopW : (⊤ : Subalgebra Λ K) ∈ normalizedBlowup F.X s.1 := ((hWsU ⊤).2 ⟨htopX, h1top⟩).1
  have htopGd : IsLogRegular (pullback F.X F.π) ⊤ := by
    have := F.reg ⊤ htopX h1top
    unfold IsLogRegular at this ⊢; rw [hps]; exact this
  set G : PointSpace Λ K := {R | R ∈ normalizedBlowup F.X s.1 ∧ IsLogRegular (pullback F.X F.π) R} with hG
  obtain ⟨hGo', hGinv', -⟩ := hT.goodOpen K 0 F hsc _ hWs
  have hGo := hGo' fun R hR _ => Or.inl (exists_pullback_eq_spanIn_singleton hM hP hπ hWs hR)
  have hGinv := hGinv' fun R hR _ => Or.inl (exists_pullback_eq_spanIn_singleton hM hP hπ hWs hR)
  have htopG : (⊤ : Subalgebra Λ K) ∈ G := ⟨htopW, htopGd⟩
  have hGV : IsNormalVariety G := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.openSubsetIsVariety Λ K G _ hWsV hGo ⟨⊤, htopG⟩
  obtain ⟨m, hmI, hmM, hmS, -, hmInv⟩ :=
    hT.exists_monomial_admissibleIdeal K 0 F hsc _ G hWs hGo
      (fun R hR => ⟨hR.2, exists_pullback_eq_spanIn_singleton hM hP hπ hWs hR.1⟩)
  have hQm : F.IsAdmissibleIdeal G m := ⟨hmI, hmInv hGinv, isCosupportedIn_of_isMonomialIdealAt hGV hmI hmM⟩
  obtain ⟨hQmb, hmbeq⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.extendByClosure_isAdmissibleIdeal Λ K 0 F _ G m hWs hGo ⟨⊤, htopG⟩ hGinv hQm
  obtain ⟨s₁, d₁, hpull₁, hnbl₁⟩ := exists_stableModel_blowup_of_isAdmissibleIdeal s hQmb
  have hW1 : F.IsBlowupModel (normalizedBlowup F.X s₁.1) := ⟨s₁.1, s₁.2, rfl⟩
  obtain ⟨hW1V, -, hW1M, -, -, -⟩ := hM.var hW1
  obtain ⟨hres1, hV1o⟩ := hN.res hWsV hQmb.1 hGo
  have hcong1 : normalizedBlowup G m = normalizedBlowup G (extendByClosure G m) := hN.congr (fun R hR => (hmbeq R hR).symm)
  have hV1o' : IsOpenSubspace (normalizedBlowup G m) (normalizedBlowup F.X s₁.1) := by rw [hnbl₁, hcong1]; exact hV1o
  have hV1mem : ∀ R', R' ∈ normalizedBlowup G m ↔ R' ∈ normalizedBlowup F.X s₁.1 ∧ ∃ R ∈ G, Dominates R' R := by
    intro R'; rw [hcong1, hres1, hnbl₁]; rfl
  have htopV1 : (⊤ : Subalgebra Λ K) ∈ normalizedBlowup G m := (hV1mem ⊤).2 ⟨VarietyProperties.top_mem_of_isNormalVariety hb hW1V, ⊤, htopG, dominates_refl _⟩
  have hV1V : IsNormalVariety (normalizedBlowup G m) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.openSubsetIsVariety Λ K _ _ hW1V hV1o' ⟨⊤, htopV1⟩
  have hV1inv : F.G.IsCoveredByHomogeneousCharts (normalizedBlowup G m) := (hN.var hGV hmI).2.2.2 F.G hGinv (hmInv hGinv)
  have hIQ : F.IsAdmissibleIdeal (normalizedBlowup G m) (pullback F.X J) := hM.pullbackIdealQuasiCoherent K 0 F _ _ J hW1 hV1o' hJ
  have hsnc1 : ∀ R ∈ normalizedBlowup G m, IsSncAt (pullback F.X F.π) R := fun R hR => (hmS R hR).1
  obtain ⟨hM1, hM2, -, hM4, hM5⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.monomialHullIsCoherentMonomial Λ K 0 F _ _ (pullback F.X J) hW1 hV1o' hsnc1 hIQ.1 hIQ.2.2
  have hπQ1 : F.IsAdmissibleIdeal (normalizedBlowup G m) (pullback F.X F.π) := hM.pullbackIdealQuasiCoherent K 0 F _ _ F.π hW1 hV1o' (hM.self F).2
  have hπmono1 : ∀ R ∈ normalizedBlowup G m, IsMonomialIdealAt (pullback F.X F.π) (pullback F.X F.π) R := fun R hR =>
    let ⟨_, hg⟩ := (hmS R hR).2
    isMonomialIdealAt_self (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_of_isCoherentIdeal hV1V hπQ1.1 hR) (exists_mem_ne_zero_of_isCoherentIdeal hV1V hπQ1.1 hR) hg
  obtain ⟨m', hm'I, hm'M, hm'S, hm'P, -, hm'Inv⟩ :=
    hT.exists_snc_logResolution K 0 F hsc _ _ _ hW1 hV1o' hsnc1 hM2 (fun R hR => (hM4 R hR).1)
  have hQm' : F.IsAdmissibleIdeal (normalizedBlowup G m) m' := ⟨hm'I, hm'Inv hV1inv (hM5 hV1inv hIQ.2.1), isCosupportedIn_of_isMonomialIdealAt hV1V hm'I hm'M⟩
  obtain ⟨hQm'b, hm'beq⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.extendByClosure_isAdmissibleIdeal Λ K 0 F _ _ m' hW1 hV1o' ⟨⊤, htopV1⟩ hV1inv hQm'
  obtain ⟨s', d', hpull', hnbl'⟩ := exists_stableModel_blowup_of_isAdmissibleIdeal s₁ hQm'b
  have hW2 : F.IsBlowupModel (normalizedBlowup F.X s'.1) := ⟨s'.1, s'.2, rfl⟩
  obtain ⟨hW2V, -, hW2M, -, -, -⟩ := hM.var hW2
  obtain ⟨hres2, hV2o⟩ := hN.res hW1V hQm'b.1 hV1o'
  have hcong2 : normalizedBlowup (normalizedBlowup G m) m' = normalizedBlowup (normalizedBlowup G m) (extendByClosure (normalizedBlowup G m) m') :=
    hN.congr (fun R hR => (hm'beq R hR).symm)
  have hV2o' : IsOpenSubspace (normalizedBlowup (normalizedBlowup G m) m') (normalizedBlowup F.X s'.1) := by rw [hnbl', hcong2]; exact hV2o
  have hV2mem : ∀ R', R' ∈ normalizedBlowup (normalizedBlowup G m) m' ↔ R' ∈ normalizedBlowup F.X s'.1 ∧ ∃ R ∈ normalizedBlowup G m, Dominates R' R := by
    intro R'; rw [hcong2, hres2, hnbl']; rfl
  have htopV2 : (⊤ : Subalgebra Λ K) ∈ normalizedBlowup (normalizedBlowup G m) m' :=
    (hV2mem ⊤).2 ⟨VarietyProperties.top_mem_of_isNormalVariety hb hW2V, ⊤, htopV1, dominates_refl _⟩
  have hV2V : IsNormalVariety (normalizedBlowup (normalizedBlowup G m) m') := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.openSubsetIsVariety Λ K _ _ hW2V hV2o' ⟨⊤, htopV2⟩
  have hJQ2 : F.IsAdmissibleIdeal (normalizedBlowup (normalizedBlowup G m) m') (pullback F.X J) := hM.pullbackIdealQuasiCoherent K 0 F _ _ J hW2 hV2o' hJ
  have hVo : IsOpenSubspace {R | R ∈ normalizedBlowup (normalizedBlowup G m) m' ∧ IsPrincipalAt (pullback F.X J) R} (normalizedBlowup (normalizedBlowup G m) m') :=
    ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.idealSheafProperties Λ).unit_open (isOpenSubspace_self hV2V) hJQ2.1).2.1
  have htopV : (⊤ : Subalgebra Λ K) ∈ {R | R ∈ normalizedBlowup (normalizedBlowup G m) m' ∧ IsPrincipalAt (pullback F.X J) R} :=
    ⟨htopV2, isPrincipalAt_of_one_mem hV2V hJQ2.1 htopV2 (one_mem_pullback_top F.var hJ.1 htopX)⟩
  refine ⟨s', {R | R ∈ normalizedBlowup (normalizedBlowup G m) m' ∧ IsPrincipalAt (pullback F.X J) R},
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.openSubsetIsVariety Λ K _ _ hV2V hVo ⟨⊤, htopV⟩, isOpenSubspace_trans hVo hV2o', ?_, ?_⟩
  · rintro R ⟨hR2, hRJ⟩
    exact ⟨⟨(hm'S R hR2).1, hm'P hπmono1 R hR2⟩, hRJ, (hN.var F.var s'.2.1).2.2.1 R ((hV2mem R).1 hR2).1⟩
  · intro w hPS
    obtain ⟨R0, ⟨hR0, hR0g⟩, hc0, -⟩ := id hPS
    have hwX : w.1 ∈ F.tube F.X := w.2.1
    obtain ⟨R2, ⟨hR2W, hc2⟩, -⟩ := hM.centre hW2 hwX
    have hR2W' : R2 ∈ normalizedBlowup (normalizedBlowup F.X s₁.1) (extendByClosure (normalizedBlowup G m) m') := hnbl' ▸ hR2W
    obtain ⟨R1, hR1, -, -, -, -, -, -, hd21⟩ := hR2W'
    have hc1 : w.1.IsCentredAt R1 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates hc2 hd21
    have hR1' : R1 ∈ normalizedBlowup (normalizedBlowup F.X s.1) (extendByClosure G m) := hnbl₁ ▸ hR1
    obtain ⟨R0', hR0', -, -, -, -, -, -, hd10⟩ := hR1'
    have e0 : R0' = R0 := hP.cen_uniq hWsV hR0' hR0 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates hc1 hd10) hc0
    rw [e0] at hd10
    have hR0G : R0 ∈ G := ⟨hR0, hR0g⟩
    have hR1V1 : R1 ∈ normalizedBlowup G m := (hV1mem R1).2 ⟨hR1, R0, hR0G, hd10⟩
    have hR2V2 : R2 ∈ normalizedBlowup (normalizedBlowup G m) m' := (hV2mem R2).2 ⟨hR2W, R1, hR1V1, hd21⟩
    have hd20 : Dominates R2 R0 := dominates_trans hd21 hd10
    obtain ⟨g, hg⟩ := (hm'S R2 hR2V2).2
    have hgR : g ∈ R2 := (mem_and_ne_zero_of_pullback_eq_spanIn_singleton hV1V hM2 hR1V1 hd21 hg).1
    have hOV1X : LiesOver (normalizedBlowup G m) F.X := fun R hR => hW1M.1 R (hV1o'.1 hR)
    have hJg : pullback F.X J R2 ⊆ spanIn R2 {g} := by
      rw [← hg, ← (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.idealSheafProperties Λ).pull_pull F.var hV1V hOV1X (hP.cen_loc hc2) ⟨R1, hR1V1, hd21⟩]
      unfold pullback
      apply spanIn_mono
      rintro f ⟨R, hR, hd, hf⟩
      exact ⟨R, hR, hd, (hM4 R hR).2 hf⟩
    have hOV2X : LiesOver (normalizedBlowup (normalizedBlowup G m) m') F.X := fun R hR => hW2M.1 R (hV2o'.1 hR)
    have hOV21 : LiesOver (normalizedBlowup (normalizedBlowup G m) m') (normalizedBlowup G m) := fun R hR => ((hV2mem R).1 hR).2
    obtain ⟨T, hTf, hTR, ⟨f0, hf0T, _⟩, hT⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal hV2V hJQ2.1 hR2V2
    obtain ⟨⟨f, hfT, hfe⟩, -⟩ := hP.norm (J := pullback F.X J) hV2V hR2V2 hc2 hTf ⟨f0, hf0T⟩ hTR hT
    have hnJ : idealNorm (normalizedBlowup (normalizedBlowup G m) m') (pullback F.X J) w.1 = idealNorm F.X J w.1 :=
      hP.norm_pull F.var hV2V hOV2X hJ.1 ⟨R2, hR2V2, hc2⟩
    have hfJ : f ∈ pullback F.X J R2 := hT ▸ subset_spanIn hfT
    have hvf : w.1.v f = idealNorm F.X J w.1 := by rw [← hfe, hnJ]
    obtain ⟨⟨g', hg', hge⟩, -⟩ := hP.norm (J := pullback (normalizedBlowup G m) (monomialHull (pullback F.X F.π) (pullback F.X J))) hV2V hR2V2 hc2
      (Set.finite_singleton g) (Set.singleton_nonempty g) (Set.singleton_subset_iff.2 hgR) hg
    rw [Set.mem_singleton_iff.1 hg'] at hge
    have hnM : idealNorm (normalizedBlowup (normalizedBlowup G m) m') (pullback (normalizedBlowup G m) (monomialHull (pullback F.X F.π) (pullback F.X J))) w.1 =
        idealNorm (normalizedBlowup G m) (monomialHull (pullback F.X F.π) (pullback F.X J)) w.1 :=
      hP.norm_pull hV1V hV2V hOV21 hM2 ⟨R2, hR2V2, hc2⟩
    have hvg : w.1.v g ≤ idealNorm F.X J w.1 := by
      rw [← hge, hnM]
      exact idealNorm_monomialHull_le hπ hJ hPS hW1 hV1V hV1o'.1 hR1V1 hc1 ⟨R0, hR0, hd10⟩ (hsnc1 R1 hR1V1) hM2 (hM1 R1 hR1V1)
    have hpos : 0 < idealNorm F.X J w.1 := hM.pos (hM.self F).1 (isOpenSubspace_self F.var) hJ.1 hJ.2.2 hwX
    have hJf := eq_spanIn_singleton_of_isCentredAt hc2 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_eq_of_isCoherentIdeal hV2V hJQ2.1 hR2V2) hgR hJg hfJ (hvf ▸ hvg) (hvf ▸ hpos)
    refine ⟨⟨R2, ⟨hR2V2, f, hJf⟩, hc2⟩, ?_, ?_⟩
    · obtain ⟨g₀, hg₀⟩ := (hN.var F.var s.2.1).2.2.1 R0 hR0
      have hsR2 : pullback F.X s.1 R2 = spanIn R2 {g₀} := by
        apply Set.Subset.antisymm
        · refine le_trans (pullback_subset_spanIn_pullback (eq_of_dominates_of_isBlowupModel hM hP hW2 hR2W) hd20 (exists_dominates_mem_space_of_isBlowupModel hM hWs hR0)) ?_
          rw [hg₀]; exact spanIn_subset_spanIn_of_subset (spanIn_subset_spanIn_of_le hd20.1)
        · have hmem : g₀ ∈ pullback F.X s.1 R2 := pullback_subset_pullback_of_dominates hd20 (hg₀ ▸ subset_spanIn (Set.mem_singleton g₀))
          have := spanIn_mono (R := R2) (Set.singleton_subset_iff.2 hmem)
          unfold pullback at this ⊢; rwa [spanIn_spanIn] at this
      have hQs2 := hM.pullbackIdealQuasiCoherent K 0 F _ _ s.1 hW2 (isOpenSubspace_self hW2V) s.2
      have hg₀M : g₀ ∈ boundaryMonoid (pullback F.X F.π) R2 := mem_boundaryMonoid_of_eq_spanIn_singleton hW2V hQs2.1 hQs2.2.2 hR2W hsR2
      have hgood2 : IsLogRegular (pullback F.X F.π) R2 := let ⟨C, _⟩ := (hm'S R2 hR2V2).1; ⟨C⟩
      refine isSeen_of_monomial_generators s.2 hR2W hgood2 hc2 (T := {g₀}) ?_ ?_ ?_
      · rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hg₀M
      · rw [Finset.coe_singleton, hsR2]
      · rw [Finset.coe_singleton, Set.singleton_subset_iff, hsR2]; exact subset_spanIn (Set.mem_singleton g₀)
    · have hmono0 : IsMonomialIdealAt (pullback F.X F.π) (extendByClosure G m) R0 := by
        unfold IsMonomialIdealAt; rw [hmbeq R0 hR0G]; exact hmM R0 hR0G
      have hss₁ : IsMonomiallyBoundedAt s s₁.1 w := isSeen_of_pullback_eq_idealMul_monomial hQmb.1 hpull₁ hR0 hR0g hc0 hmono0
      have hmono1 : IsMonomialIdealAt (pullback F.X F.π) (extendByClosure (normalizedBlowup G m) m') R1 := by
        unfold IsMonomialIdealAt; rw [hm'beq R1 hR1V1]; exact hm'M R1 hR1V1
      have hgood1 : IsLogRegular (pullback F.X F.π) R1 := let ⟨C, _⟩ := hsnc1 R1 hR1V1; ⟨C⟩
      have hs₁s' : IsMonomiallyBoundedAt s₁ s'.1 w := isSeen_of_pullback_eq_idealMul_monomial hQm'b.1 hpull' hR1 hgood1 hc1 hmono1
      exact hGX.2.2.2.2.1 s₁ s s'.1 w s'.2 hss₁ hs₁s'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.localStepOnAllFrames_of_toric (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hNF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ)
    (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricClosingProperties Λ t) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.UniformLocalSncPrincipalization Λ p κ red s t φ := by
  intro hB K _ _ _ F hF
  haveI := hB.isDomain
  haveI := hB.isNoetherianRing_of_frobeniusLiftBase
  haveI := hB.charZero
  haveI : Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ) := ⟨hNF⟩
  exact localStep_of_toric_of_principalBoundary hT F.toEquivariantBoundaryVariety F.algebraMap_mem_boundaryIdeal hF.2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
