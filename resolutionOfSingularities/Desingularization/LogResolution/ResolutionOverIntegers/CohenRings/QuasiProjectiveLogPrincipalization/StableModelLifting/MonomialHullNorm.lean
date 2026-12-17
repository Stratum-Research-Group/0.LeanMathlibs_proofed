import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.SeenOfMonomialGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.LocalMonomialization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness 
universe u

variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ)]
  {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.LocalMonomialization.idealNorm_monomialHull_le {F : EquivariantBoundaryVariety Λ K 0} (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) {s : StableModel F} {J : IdealSheaf Λ K}
    (hJ : F.IsAdmissibleIdeal F.X J) {w : NormSphere F} (hPS : IsMonomiallyBoundedAt s J w)
    {W1 V1 : PointSpace Λ K} (hW1 : F.IsBlowupModel W1) (hV1V : IsNormalVariety V1) (hV1W : V1 ⊆ W1) {R1 : Subalgebra Λ K}
    (hR1 : R1 ∈ V1) (hc1 : w.1.IsCentredAt R1) (hR1s : ∃ R ∈ normalizedBlowup F.X s.1, Dominates R1 R)
    (hsnc : IsSncAt (pullback F.X F.π) R1) {Mh : IdealSheaf Λ K} (hMhI : IsCoherentIdeal V1 Mh)
    (hMh : ∀ C : LogCoordinates R1 (pullback F.X F.π R1), IsPositiveOrthant C → Mh R1 = monomialHullInChart R1 C.boundaryEquation (pullback F.X J R1)) :
    idealNorm V1 Mh w.1 ≤ idealNorm F.X J w.1 := by
  have hM := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.modelProperties Λ
  have hP := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.valuativePointProperties Λ
  obtain ⟨Rs, ⟨hRs, -⟩, hcR, T, hTmono, hJT, hTw⟩ := hPS
  obtain ⟨Rs', hRs', hdRs'⟩ := hR1s
  have hWs : F.IsBlowupModel (normalizedBlowup F.X s.1) := ⟨s.1, s.2, rfl⟩
  have hWsV := (hM.var hWs).1
  have hRsR : Rs' = Rs := hP.cen_uniq hWsV hRs' hRs (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates hc1 hdRs') hcR
  rw [hRsR] at hdRs'
  obtain ⟨R0, hR0, hc0⟩ := w.2.1.2.2
  have hJ0 : 0 ≤ idealNorm F.X J w.1 := (hP.norm_ops F.var hJ.1 hJ.1 ⟨R0, hR0, hc0⟩).2.2.2.2.1
  have hsep1 := eq_of_dominates_of_isBlowupModel hM hP hW1 (hV1W hR1)
  have hoverRs := exists_dominates_mem_space_of_isBlowupModel hM hWs hRs
  obtain ⟨h, hh⟩ := exists_pullback_eq_spanIn_singleton hM hP hπ hWs hRs
  have hTmono1 : (↑T : Set K) ⊆ boundaryMonoid (pullback F.X F.π) R1 := by
    intro m hm
    obtain ⟨hmR, hm0, hrad⟩ := hTmono hm
    refine ⟨hdRs'.1 hmR, hm0, ?_⟩
    have h1 : pullback F.X F.π R1 ⊆ spanIn R1 (pullback F.X F.π Rs) := pullback_subset_spanIn_pullback hsep1 hdRs' hoverRs
    rw [hh] at h1 hrad
    have hhm : h ∈ radicalIn Rs {m} := hrad (subset_spanIn (Set.mem_singleton h))
    exact le_trans h1 (le_trans (spanIn_subset_spanIn_of_subset (spanIn_subset_spanIn_of_le hdRs'.1)) (spanIn_subset_radicalIn_of_le hdRs'.1 hhm))
  have hJ1 : pullback F.X J R1 ⊆ spanIn R1 ↑T :=
    le_trans (pullback_subset_spanIn_pullback hsep1 hdRs' hoverRs) (spanIn_subset_spanIn_of_subset (le_trans hJT (spanIn_subset_spanIn_of_le hdRs'.1)))
  obtain ⟨C, hC⟩ := hsnc
  have hMT : Mh R1 ⊆ spanIn R1 ↑T := by
    rw [hMh C hC]; exact monomialHullInChart_subset_spanIn C hC hTmono1 hJ1
  obtain ⟨S, hSf, hSR, ⟨f0, hf0, _⟩, hS⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal hV1V hMhI hR1
  obtain ⟨⟨g0, hg0S, hg0⟩, -⟩ := hP.norm (J := Mh) hV1V hR1 hc1 hSf ⟨f0, hf0⟩ hSR hS
  rw [hg0]
  exact toFun_le_of_mem_spanIn hc1 (fun m hm => (hTmono1 hm).1) hJ0 (fun m hm => hTw m (Finset.mem_coe.1 hm)) g0
    (hMT (hS ▸ subset_spanIn hg0S))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.LocalMonomialization.exists_stableModel_blowup_of_isAdmissibleIdeal {F : EquivariantBoundaryVariety Λ K 0} (t : StableModel F) {m₀ : IdealSheaf Λ K} (hm₀ : F.IsAdmissibleIdeal (normalizedBlowup F.X t.1) m₀) :
    ∃ (t' : StableModel F) (d : ℕ), (∀ R ∈ normalizedBlowup F.X t.1, pullback F.X t'.1 R = idealMul (idealPow (pullback F.X t.1) d) m₀ R) ∧
      normalizedBlowup F.X t'.1 = normalizedBlowup (normalizedBlowup F.X t.1) m₀ := by
  have hM := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.modelProperties Λ
  have hWt : F.IsBlowupModel (normalizedBlowup F.X t.1) := ⟨t.1, t.2, rfl⟩
  obtain ⟨hWV, hWI, -, -, -, -⟩ := hM.var hWt
  have hQt := hM.pullbackIdealQuasiCoherent K 0 F _ _ t.1 hWt (isOpenSubspace_self hWV) t.2
  obtain ⟨d₀, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.blowupBlowupEqBlowupMul Λ F.var t.2.1 hm₀.1
  obtain ⟨hpull, hnbl⟩ := hd d₀ le_rfl
  have hQK : F.IsAdmissibleIdeal (normalizedBlowup F.X t.1) (idealMul (idealPow (pullback F.X t.1) d₀) m₀) := by
    have h1 := (hM.qops hWt (isOpenSubspace_self hWV) hQt hQt).2.2.1 d₀
    exact (hM.qops hWt (isOpenSubspace_self hWV) h1 hm₀).1
  have hCG := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.extensionByClosure Λ F.var hWV hQK.1
  have hQ : F.IsAdmissibleIdeal F.X (extendByClosure (normalizedBlowup F.X t.1) (idealMul (idealPow (pullback F.X t.1) d₀) m₀)) :=
    ⟨hCG.1, hCG.2.2.2 F.G F.inv hWI hQK.2.1, fun R hR => by
      rw [(Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.idealSheafProperties Λ).pull_self F.var F.idl hR]; exact hCG.2.2.1 F.π F.idl hQK.2.2 R hR⟩
  exact ⟨⟨_, hQ⟩, d₀, hpull, hnbl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.LocalMonomialization
