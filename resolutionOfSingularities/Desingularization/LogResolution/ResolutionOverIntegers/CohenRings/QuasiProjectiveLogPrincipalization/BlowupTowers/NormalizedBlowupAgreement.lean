import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CommonStableModelOverOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.StableIdealLocalHypothesis
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen.CenterUnderDomination end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen.CenterUnderDomination

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace CommonStableModel
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb mt : ℕ} (sb : Fin eb → k) (tb : Fin mt → k) (φ : k →+* k)

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen.CenterUnderDomination in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonStableModel.normalizedBlowupsAgreeOfNormPowEq_of_finiteNormalization (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization k) : NormalizedBlowupsAgreeOfNormPowEq k p κ red sb tb φ := by
  intro hBR K _ _ _ O _ _ _ Vp j F hBE W₀ W₁ V₀ V₁ O' I J D hW₀ hW₁ hV₀ hV₁ hO0 hO1 hI hJ hIc hJc hD hn
  rcases O'.eq_empty_or_nonempty with hE | hNE
  · subst hE; ext R; simp [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart]
  have hPt := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hBR
  have hMod := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties k hBR hFN
  have hNb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties k hBR hFN
  have hNb2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupCalculus k hBR hFN
  have hOV := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.openSubsetIsVariety k hBR
  have vW0 : IsNormalVariety W₀ := (hMod.var hW₀).1
  have vW1 : IsNormalVariety W₁ := (hMod.var hW₁).1
  have vV0 : IsNormalVariety V₀ := hOV K V₀ W₀ vW0 hV₀ (hNE.mono hO0.1)
  have vV1 : IsNormalVariety V₁ := hOV K V₁ W₁ vW1 hV₁ (hNE.mono hO1.1)
  have vO : IsNormalVariety O' := hOV K O' V₁ vV1 hO1 hNE
  have hres : ∀ (V : PointSpace k K) (L : IdealSheaf k K), IsNormalVariety V → IsCoherentIdeal V L → IsOpenSubspace O' V →
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart (normalizedBlowup V L) O' = normalizedBlowup O' L := by
    intro V L hv hL hO
    rw [(hNb.res hv hL hO).1]
    rfl
  rw [hres V₁ J vV1 hJ hO1, hres V₀ I vV0 hI hO0]
  have hIO : IsCoherentIdeal O' I := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen.IdealSheafMonotonicity.isCoherentIdeal_mono hI hO0.1
  have hJO : IsCoherentIdeal O' J := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen.IdealSheafMonotonicity.isCoherentIdeal_mono hJ hO1.1
  have hpow : IsCoherentIdeal O' (idealPow I D) := ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hBR).ops hIO hIO).2.2.1 D
  have hOO : IsOpenSubspace O' O' := ⟨subset_rfl, hO1.2⟩
  have hloc := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.eqIntegralClosureOfEqIdealNorm k hBR hFN) K j F W₁ O' J (idealPow I D) hW₁ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen.IdealSheafMonotonicity.isOpenSubspace_trans hO1 hV₁) hJO hpow ?_
  · rw [hloc.2]
    exact hNb2.pow vO hIO (by omega)
  intro w hw
  obtain ⟨R, hRO, hcR⟩ := hw.2.2
  have hex : ∃ R ∈ O', w.IsCentredAt R := ⟨R, hRO, hcR⟩
  rw [(hPt.norm_ops vO hIO hIO hex).2.2.1 D]
  by_cases hz : idealNorm F.X F.π w < 1
  · have hwX : w ∈ F.tube F.X := by
      rw [← (hMod.var hW₁).2.2.2.2.1]
      exact ⟨hw.1, hw.2.1, R, hV₁.1 (hO1.1 hRO), hcR⟩
    obtain ⟨P, hP⟩ := hBE w ⟨hwX, hz⟩
    have hz' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P < 1 := by rw [PointShadow.untiltIdealNorm_eq_idealNorm hP]; exact hz
    have hPZ : P ∈ boundaryPoints (Vp := Vp) (t := tb) F O' := by
      refine ⟨⟨?_, ?_, ⟨R, hRO, (PointShadow.isCenteredAt_iff_isCenter hP R).1 hcR⟩, hz'⟩, hz'⟩
      · rw [← hP.1]; exact hw.1
      · rw [← hP.1]; exact hw.2.1
    have h := hn P hPZ
    rw [PointShadow.untiltIdealNorm_eq_idealNorm hP, PointShadow.untiltIdealNorm_eq_idealNorm hP] at h
    rw [hPt.norm_res vV1 hO1.1 hex, hPt.norm_res vV0 hO0.1 hex]
    exact h
  · have hwX : w ∈ F.tube F.X := by
      rw [← (hMod.var hW₁).2.2.2.2.1]
      exact ⟨hw.1, hw.2.1, R, hV₁.1 (hO1.1 hRO), hcR⟩
    obtain ⟨R', hR'X, hcR'⟩ := hwX.2.2
    have hX1 : idealNorm F.X F.π w = 1 :=
      le_antisymm (hPt.norm_ops F.var F.idl F.idl ⟨R', hR'X, hcR'⟩).2.2.2.2.2.1 (not_lt.1 hz)
    have h1X : (1 : K) ∈ F.π R' :=
      ((hPt.norm_ops F.var F.idl F.idl ⟨R', hR'X, hcR'⟩).2.2.2.2.2.2 R' hR'X hcR').1 hX1
    obtain ⟨R'', hR''X, hd⟩ := (hMod.var hW₁).2.2.1.1 R (hV₁.1 (hO1.1 hRO))
    have hR'' : R'' = R' := hPt.cen_uniq F.var hR''X hR'X (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen.CenterUnderDomination.isCentredAt_of_dominates hcR hd) hcR'
    subst hR''
    have hpi : (1 : K) ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F R := Submodule.subset_span ⟨R'', hR''X, hd, h1X⟩
    have hone : ∀ L : IdealSheaf k K, IsCoherentIdeal O' L → IsCosupportedIn O' L (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) → idealNorm O' L w = 1 := by
      intro L hL hLc
      obtain ⟨-, n, hn1⟩ := hLc R hRO hpi
      rw [one_pow] at hn1
      have h1 : (1 : K) ∈ L R := by
        rw [← ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hBR).at_pt hOO hL hRO).2.1]; exact hn1
      exact ((hPt.norm_ops vO hL hL hex).2.2.2.2.2.2 R hRO hcR).2 h1
    rw [hone J hJO (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen.IdealSheafMonotonicity.isCosupportedIn_of_subset hJc hO1.1), hone I hIO (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen.IdealSheafMonotonicity.isCosupportedIn_of_subset hIc hO0.1), one_pow]

end
end CommonStableModel
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
