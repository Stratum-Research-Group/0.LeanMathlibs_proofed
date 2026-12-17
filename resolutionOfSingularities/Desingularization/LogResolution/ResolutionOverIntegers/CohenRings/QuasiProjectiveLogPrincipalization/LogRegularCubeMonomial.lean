import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.NormalizedBlowupDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BaseInvertibleBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.PullbackToExtension end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.PullbackToExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension

namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.PullToExtensionMonomial
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.PullbackToExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Set
universe u

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.PullToExtensionMonomial.monomialAtPullToExtension_of_logRegularOfCube (hG2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularOfCube k tb) : MonomialAtPullToExtension k p κ red sb tb φ := by
  classical
  intro hRB K _ _ _ O _ _ _ V B T hV hB i s J hJ w hps
  have := hasBoundaryVariety_of_frobeniusLiftBase hRB
  have := faithfulSMul_field T i
  have := faithfulSMul_field T (i+1)
  have hT : IsTranscendentalTowerStep T i := isTranscendentalTowerStep T i
  have hs : (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X s.1 := isAdmissibleIdeal_of_isStableOn _ s.2
  have hJq : (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X J := isAdmissibleIdeal_of_isStableOn _ hJ
  obtain ⟨R, hRg, hcR, Tm, hTm, hJT, hTv⟩ := hps
  obtain ⟨⟨hwX, hw1, R0, hR0, hc0⟩, -⟩ := w.2
  have hcos : IsCosupportedIn (T.X' i).F.X s.1 (T.X' i).F.π := fun R1 hR1 => by
    have := hs.2.2 R1 hR1
    rwa [(HasBoundaryVarietyAxioms.idls (k := k)).pull_self (T.X' i).F.var (T.X' i).F.idl hR1] at this
  have h1 : (1 : T.Kf (i+1)) ∈ pullToExtension (T.X' i).F.X s.1 w.1.R := by
    obtain ⟨-, n, hn⟩ := isCosupportedIn_pullToExtension hT hcos w.1.R hwX hw1
    rw [one_pow] at hn
    simpa only [spanIn, pullToExtension, Submodule.span_eq] using hn
  obtain ⟨R', hR'N, hcR'⟩ := NormalizedBlowupCalculus.exists_mem_normalizedBlowup_isCenteredAt (HasBoundaryVarietyAxioms.base (k := k)) (HasBoundaryVarietyAxioms.var (k := k)) (HasBoundaryVarietyAxioms.normalizedBlowupProperties (k := k)) (HasBoundaryVarietyAxioms.valuation_point (k := k)) (T.X' (i+1)).F.var
    (isCoherentIdeal_pullToExtension hT hs.1) w.1 hR0 hc0 hwX h1
  have hcube : normalizedBlowup (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X s.1) =
      cube (normalizedBlowup (T.X' i).F.X s.1) (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i) := by
    rw [T.isCube i]
    exact (HasBoundaryVarietyAxioms.toricExtensionBlowupComm (k := k)) (T.Kf i) i (T.X' i).F 1 one_pos (T.Kf (i+1)) (T.μ i) hT.1 hT.2.1 s.1 hs
  have hR'c : R' ∈ cube (ToricExtensionNormalizedBlowup.blowupFrame (HasBoundaryVarietyAxioms.base (k := k)) (HasBoundaryVarietyAxioms.var (k := k)) (HasBoundaryVarietyAxioms.idls (k := k)) (HasBoundaryVarietyAxioms.normalizedBlowupProperties (k := k)) (T.X' i).F hs).X
      (ToricExtensionNormalizedBlowup.blowupFrame (HasBoundaryVarietyAxioms.base (k := k)) (HasBoundaryVarietyAxioms.var (k := k)) (HasBoundaryVarietyAxioms.idls (k := k)) (HasBoundaryVarietyAxioms.normalizedBlowupProperties (k := k)) (T.X' i).F hs).π 1 (T.μ i) := by
    show R' ∈ cube (normalizedBlowup (T.X' i).F.X s.1) (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)
    rw [← hcube]; exact hR'N
  obtain ⟨hloc, R1, hR1, hd1, -⟩ := (HasBoundaryVarietyAxioms.cubeOver (k := k)) (T.Kf i) i
    (ToricExtensionNormalizedBlowup.blowupFrame (HasBoundaryVarietyAxioms.base (k := k)) (HasBoundaryVarietyAxioms.var (k := k)) (HasBoundaryVarietyAxioms.idls (k := k)) (HasBoundaryVarietyAxioms.normalizedBlowupProperties (k := k)) (T.X' i).F hs) 1 one_pos (T.Kf (i+1)) (T.μ i)
    hT.1 hT.2.1 R' hR'c
  have hc1 : (restrictToSubfield w.1).IsCentredAt R1 := ToricExtensionTube.isCentredAt_of_dominates hd1 (RationalIdealNorm.resTo_restrict w.1) hcR'
  have hNV : IsNormalVariety (normalizedBlowup (T.X' i).F.X s.1) := ((HasBoundaryVarietyAxioms.model (k := k)).var ⟨s.1, hs, rfl⟩).1
  have hRR1 : R = R1 := (HasBoundaryVarietyAxioms.valuation_point (k := k)).cen_uniq hNV hRg.1 hR1 hcR hc1
  subst hRR1
  have hdom := dominates_of_mem_normalizedBlowup (T.X' i).F.var hRg.1 hloc hd1
  have hprin : IsPrincipalAt (pullback (T.X' i).F.X (T.X' i).F.π) R :=
    exists_pullback_eq_span_of_isPrincipalAt (HasBoundaryVarietyAxioms.valuation_point (k := k)) (T.X' i).F (isPrincipalAt_boundaryIdeal T i) hRg.1 hcR
  have hGood := hG2 (T.Kf i) i (T.X' i).F (OrderReductionOnBalls.BaseBoundaryVariety.boundaryContainsParameters_frameOverBase HasBoundaryVarietyAxioms.base hB.2.1 (T.X' i)) 1 one_pos (T.Kf (i+1)) (T.μ i) hT.1 hT.2.1 s.1 hs R hRg.1 hRg.2 hprin R'
    (by rw [← T.isCube i]; exact hR'N) hd1
  have e : pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π = pullback (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X (T.X' i).F.π) := by
    funext R''
    unfold pullback
    congr 1
    ext f
    constructor
    · rintro ⟨R3, hCentreMem, hd, hf⟩; exact ⟨R3, hCentreMem, hd, by rwa [← hT.2.2 R3 hCentreMem]⟩
    · rintro ⟨R3, hCentreMem, hd, hf⟩; exact ⟨R3, hCentreMem, hd, by rwa [hT.2.2 R3 hCentreMem]⟩
  refine ⟨R', ⟨hR'N, ?_⟩, hcR', Tm.image (algebraMap (T.Kf i) (T.Kf (i+1))), ?_, ?_, ?_⟩
  · rw [e, T.isCube i]; exact hGood
  · intro m' hm'
    rw [Finset.coe_image] at hm'
    obtain ⟨m, hm, rfl⟩ := hm'
    obtain ⟨hmR, hm0, hrad⟩ := hTm hm
    refine ⟨hd1.1 hmR, (map_ne_zero _).2 hm0, ?_⟩
    rw [e]
    exact pullback_pullToExtension_subset hdom (fun S hS => CubeExtension.spanIn_subset_radicalIn hS) (fun f hf => algebraMap_mem_radicalIn_of_le_comapBase hd1.1 (hrad hf))
  · refine pullback_pullToExtension_subset hdom (fun S hS => fun x hx => (Submodule.span_le.2 hS) hx) (fun f hf => ?_)
    have := algebraMap_mem_spanIn_image (R' := R') (fun a ha => hd1.1 ha) (hJT hf)
    rwa [Finset.coe_image]
  · intro m' hm'
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hm'
    show w.1.v (algebraMap (T.Kf i) (T.Kf (i+1)) m) ≤ _
    rw [idealNorm_pullToExtension_eq hT hJq.1 w]
    exact hTv m hm
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.PullToExtensionMonomial
