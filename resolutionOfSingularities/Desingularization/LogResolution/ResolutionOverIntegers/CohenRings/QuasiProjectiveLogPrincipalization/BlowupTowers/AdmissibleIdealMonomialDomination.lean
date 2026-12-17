import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TorusFrameHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.MonomialBoundedness
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NonSimplicialStratumRemoval
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarSubdivisionMultiplicity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogResolutionOfToricResolution
import Desingularization.CommutativeAlgebra.NonzeroBoxPoint
import Desingularization.CommutativeAlgebra.StarSubdivisionIndex
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness

namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.LocalMonomialization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.LocalMonomialization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialBlowup
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators 
open Classical
universe u

variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsNoetherianRing Λ] [CharZero Λ] [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ)]
  {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialBlowup.isDominatedByMonomials_of_monomial_generators {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {t I : IdealSheaf Λ K} (ht : F.IsAdmissibleIdeal F.X t) (hI : F.IsAdmissibleIdeal F.X I)
    {w : LocalSeminorm Λ K} {R : Subalgebra Λ K} (hR : R ∈ normalizedBlowup F.X t) (hgood : IsLogRegular (pullback F.X F.π) R) (hc : w.IsCentredAt R)
    {T : Finset K} (hT : (↑T : Set K) ⊆ boundaryMonoid (pullback F.X F.π) R) (hIT : pullback F.X I R ⊆ spanIn R ↑T)
    (hTSubPullback : (↑T : Set K) ⊆ pullback F.X I R) : IsDominatedByMonomials F t I w := by
  have hWt : F.IsBlowupModel (normalizedBlowup F.X t) := ⟨t, ht, rfl⟩
  obtain ⟨hWV, -, hWM, -, -, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.modelProperties Λ).var hWt
  have hIW : IsCoherentIdeal (normalizedBlowup F.X t) (pullback F.X I) :=
    ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.modelProperties Λ).pullbackIdealQuasiCoherent K j F _ _ I hWt (isOpenSubspace_self hWV) hI).1
  refine ⟨R, hR, hgood, hc, T, hT, hIT, fun m hm => ?_⟩
  obtain ⟨S, hSf, hSR, ⟨f0, hf0, _⟩, hS⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal hWV hIW hR
  have h1 := ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.valuativePointProperties Λ).norm (J := pullback F.X I) hWV hR hc hSf ⟨f0, hf0⟩ hSR hS).2 m
    (hTSubPullback (Finset.mem_coe.2 hm))
  rwa [(Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.valuativePointProperties Λ).norm_pull F.var hWV hWM.1 hI.1 ⟨R, hR, hc⟩] at h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialBlowup.isDominatedByMonomials_of_pullback_eq_pow_mul {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {t t' : IdealSheaf Λ K} (ht : F.IsAdmissibleIdeal F.X t) (ht' : F.IsAdmissibleIdeal F.X t')
    {m₀ : IdealSheaf Λ K} {d : ℕ} (hm₀ : IsCoherentIdeal (normalizedBlowup F.X t) m₀)
    (hpull : ∀ R ∈ normalizedBlowup F.X t, pullback F.X t' R = idealMul (idealPow (pullback F.X t) d) m₀ R)
    {w : LocalSeminorm Λ K} {R : Subalgebra Λ K} (hR : R ∈ normalizedBlowup F.X t) (hgood : IsLogRegular (pullback F.X F.π) R) (hc : w.IsCentredAt R)
    (hmono : IsMonomialIdealAt (pullback F.X F.π) m₀ R) : IsDominatedByMonomials F t t' w := by
  have hWt : F.IsBlowupModel (normalizedBlowup F.X t) := ⟨t, ht, rfl⟩
  obtain ⟨hWV, -, -, -, -, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.modelProperties Λ).var hWt
  have hQt := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.modelProperties Λ).pullbackIdealQuasiCoherent K j F _ _ t hWt (isOpenSubspace_self hWV) ht
  obtain ⟨g, hg⟩ := ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.normalizedBlowupProperties Λ).var F.var ht.1).2.2.1 R hR
  have hgM : g ∈ boundaryMonoid (pullback F.X F.π) R := mem_boundaryMonoid_of_eq_spanIn_singleton hWV hQt.1 hQt.2.2 hR hg
  obtain ⟨S, hSf, -, -, hS⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal hWV hm₀ hR
  obtain ⟨T, hT, hTe⟩ := exists_finset_boundaryMonoid_generators_of_isMonomialIdealAt hmono hSf hS
  obtain ⟨h1, h2⟩ := idealMul_idealPow_eq_spanIn_pow_mul hg hTe (fun x hx => (hT hx).1) d
  refine isDominatedByMonomials_of_monomial_generators ht ht' hR hgood hc (T := T.image (fun x => g ^ d * x)) ?_
    (by rw [hpull R hR]; exact h1) (by rw [hpull R hR]; exact h2)
  intro y hy
  rw [Finset.coe_image] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators.mul_mem_boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators.pow_mem_boundaryMonoid hgM d) (hT hx).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialBlowup.exists_isAdmissibleIdeal_normalizedBlowup_eq {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {t : IdealSheaf Λ K} (ht : F.IsAdmissibleIdeal F.X t) {m₀ : IdealSheaf Λ K}
    (hm₀ : F.IsAdmissibleIdeal (normalizedBlowup F.X t) m₀) :
    ∃ (t' : IdealSheaf Λ K) (d : ℕ), F.IsAdmissibleIdeal F.X t' ∧ (∀ R ∈ normalizedBlowup F.X t, pullback F.X t' R = idealMul (idealPow (pullback F.X t) d) m₀ R) ∧
      normalizedBlowup F.X t' = normalizedBlowup (normalizedBlowup F.X t) m₀ := by
  have hM := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.modelProperties Λ
  have hWt : F.IsBlowupModel (normalizedBlowup F.X t) := ⟨t, ht, rfl⟩
  obtain ⟨hWV, hWI, -, -, -, -⟩ := hM.var hWt
  have hQt := hM.pullbackIdealQuasiCoherent K j F _ _ t hWt (isOpenSubspace_self hWV) ht
  obtain ⟨d₀, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.blowupBlowupEqBlowupMul Λ F.var ht.1 hm₀.1
  obtain ⟨hpull, hnbl⟩ := hd d₀ le_rfl
  have hQK : F.IsAdmissibleIdeal (normalizedBlowup F.X t) (idealMul (idealPow (pullback F.X t) d₀) m₀) := by
    have h1 := (hM.qops hWt (isOpenSubspace_self hWV) hQt hQt).2.2.1 d₀
    exact (hM.qops hWt (isOpenSubspace_self hWV) h1 hm₀).1
  have hCG := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.extensionByClosure Λ F.var hWV hQK.1
  have hQ : F.IsAdmissibleIdeal F.X (extendByClosure (normalizedBlowup F.X t) (idealMul (idealPow (pullback F.X t) d₀) m₀)) :=
    ⟨hCG.1, hCG.2.2.2 F.G F.inv hWI hQK.2.1, fun R hR => by
      rw [(Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.idealSheafProperties Λ).pull_self F.var F.idl hR]; exact hCG.2.2.1 F.π F.idl hQK.2.2 R hR⟩
  exact ⟨_, d₀, hQ, hpull, hnbl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialBlowup.monomialHull_norm_le {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) {s J : IdealSheaf Λ K}
    (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J) {w : LocalSeminorm Λ K} (hw : w ∈ F.normSphere) (hPS : IsDominatedByMonomials F s J w)
    {W1 V1 : PointSpace Λ K} (hW1 : F.IsBlowupModel W1) (hV1V : IsNormalVariety V1) (hV1W : V1 ⊆ W1) {R1 : Subalgebra Λ K}
    (hR1 : R1 ∈ V1) (hc1 : w.IsCentredAt R1) (hR1s : ∃ R ∈ normalizedBlowup F.X s, Dominates R1 R)
    (hsnc : IsSncAt (pullback F.X F.π) R1) {Mh : IdealSheaf Λ K} (hMhI : IsCoherentIdeal V1 Mh)
    (hMh : ∀ C : LogCoordinates R1 (pullback F.X F.π R1), IsPositiveOrthant C → Mh R1 = monomialHullInChart R1 C.boundaryEquation (pullback F.X J R1)) :
    idealNorm V1 Mh w ≤ idealNorm F.X J w := by
  have hM := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.modelProperties Λ
  have hP := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.valuativePointProperties Λ
  obtain ⟨Rs, hRs, -, hcR, T, hTmono, hJT, hTw⟩ := hPS
  obtain ⟨Rs', hRs', hdRs'⟩ := hR1s
  have hWs : F.IsBlowupModel (normalizedBlowup F.X s) := ⟨s, hs, rfl⟩
  have hWsV := (hM.var hWs).1
  have hRsR : Rs' = Rs := hP.cen_uniq hWsV hRs' hRs (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates hc1 hdRs') hcR
  rw [hRsR] at hdRs'
  obtain ⟨R0, hR0, hc0⟩ := hw.1.2.2
  have hJ0 : 0 ≤ idealNorm F.X J w := (hP.norm_ops F.var hJ.1 hJ.1 ⟨R0, hR0, hc0⟩).2.2.2.2.1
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

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialBlowup
