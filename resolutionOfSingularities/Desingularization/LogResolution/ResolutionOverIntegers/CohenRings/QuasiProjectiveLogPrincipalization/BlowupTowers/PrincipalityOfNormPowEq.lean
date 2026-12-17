import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.NormalizedBlowupAgreement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.StableIdealPrincipalHypothesis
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
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen.NormalVarietyLocalSubalgebra end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen.NormalVarietyLocalSubalgebra

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace CommonStableModel
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb mt : ℕ} (sb : Fin eb → k) (tb : Fin mt → k) (φ : k →+* k)

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen.CenterUnderDomination Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen.NormalVarietyLocalSubalgebra in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonStableModel.isPrincipalAtOfNormPowEq_of_finiteNormalization (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization k) : IsPrincipalAtOfNormPowEq k p κ red sb tb φ := by
  intro hBR K _ _ _ O _ _ _ Vp j F hBE W₀ W₁ W₂ V₀ V₁ O' A J₀ J₁ D₀ D₁ R hW₀ hW₁ hW₂ hV₀ hV₁ hO0 hO1 hA hdomA
    hJ0 hJ1 hJ0c hJ1c hD0 hD1 hRA hpr0 hn
  have hPt := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hBR
  have hMod := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties k hBR hFN
  have hId := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hBR
  have hOV := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.openSubsetIsVariety k hBR
  have hBa := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hBR
  obtain ⟨R₀, hR₀O, hdR⟩ := hdomA R hRA
  have hNE : O'.Nonempty := ⟨R₀, hR₀O⟩
  have vW0 : IsNormalVariety W₀ := (hMod.var hW₀).1
  have vW1 : IsNormalVariety W₁ := (hMod.var hW₁).1
  have vW2 : IsNormalVariety W₂ := (hMod.var hW₂).1
  have vV0 : IsNormalVariety V₀ := hOV K V₀ W₀ vW0 hV₀ (hNE.mono hO0.1)
  have vV1 : IsNormalVariety V₁ := hOV K V₁ W₁ vW1 hV₁ (hNE.mono hO1.1)
  have vA : IsNormalVariety A := hOV K A W₂ vW2 hA ⟨R, hRA⟩
  have hAA : IsOpenSubspace A A := ⟨subset_rfl, hA.2⟩
  have ovA0 : LiesOver A V₀ := fun R' hR' => by
    obtain ⟨R₂, h, hd⟩ := hdomA R' hR'
    exact ⟨R₂, hO0.1 h, hd⟩
  have ovA1 : LiesOver A V₁ := fun R' hR' => by
    obtain ⟨R₂, h, hd⟩ := hdomA R' hR'
    exact ⟨R₂, hO1.1 h, hd⟩
  have ovV1X : LiesOver V₁ F.X := fun R' hR' => (hMod.var hW₁).2.2.1.1 R' (hV₁.1 hR')
  have hpi1 := hId.pull_idl vV1 hAA ovA1 hJ1
  have hpi0 := hId.pull_idl vV0 hAA ovA0 hJ0
  have hcos1 : IsCosupportedIn A (pullback V₁ J₁) (pullback F.X F.π) := by
    intro R' hR'
    have h : pullback V₁ (pullback F.X F.π) R' ⊆ radicalIn R' (pullback V₁ J₁ R') := hpi1.2.1 _ hJ1c R' hR'
    rwa [hId.pull_pull F.var vV1 ovV1X (isLocalSubalgebra_of_mem_isNormalVariety hBa vA hR') (ovA1 R' hR')] at h
  obtain ⟨g, hg⟩ := hpr0
  have hat0 := hId.at_pt hAA hpi0.1 hRA
  have hgR : g ∈ R := hat0.1 (by rw [hg]; exact Submodule.subset_span (Set.mem_singleton g))
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hat0
    have hf : f ∈ pullback V₀ J₀ R := by rw [hT]; exact Submodule.subset_span hfT
    rw [hg] at hf
    simp [spanIn] at hf
    exact hf0 hf
  have hwX : ∀ w ∈ F.tube {R}, w ∈ F.tube F.X := by
    intro w hw
    obtain ⟨R₁, hR₁, hc⟩ := hw.2.2
    rw [Set.mem_singleton_iff] at hR₁
    subst hR₁
    rw [← (hMod.var hW₂).2.2.2.2.1]
    exact ⟨hw.1, hw.2.1, R₁, hA.1 hRA, hc⟩
  have hone : ∀ w ∈ F.tube {R}, ¬ idealNorm F.X F.π w < 1 → ∀ (V W : PointSpace k K) (L : IdealSheaf k K), F.IsBlowupModel W →
      IsOpenSubspace V W → IsNormalVariety V → IsCoherentIdeal V L → IsCosupportedIn V L (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) → R₀ ∈ V → idealNorm V L w = 1 := by
    intro w hw hz V W L hW hV vV hL hLc hR₀V
    obtain ⟨R₁, hR₁, hc⟩ := hw.2.2
    rw [Set.mem_singleton_iff] at hR₁
    subst hR₁
    have hc0 : w.IsCentredAt R₀ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen.CenterUnderDomination.isCentredAt_of_dominates hc hdR
    obtain ⟨R', hR'X, hcR'⟩ := (hwX w hw).2.2
    have hX1 : idealNorm F.X F.π w = 1 :=
      le_antisymm (hPt.norm_ops F.var F.idl F.idl ⟨R', hR'X, hcR'⟩).2.2.2.2.2.1 (not_lt.1 hz)
    have h1X : (1 : K) ∈ F.π R' :=
      ((hPt.norm_ops F.var F.idl F.idl ⟨R', hR'X, hcR'⟩).2.2.2.2.2.2 R' hR'X hcR').1 hX1
    obtain ⟨R'', hR''X, hd⟩ := (hMod.var hW).2.2.1.1 R₀ (hV.1 hR₀V)
    have hR'' : R'' = R' := hPt.cen_uniq F.var hR''X hR'X (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen.CenterUnderDomination.isCentredAt_of_dominates hc0 hd) hcR'
    subst hR''
    have hpi : (1 : K) ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F R₀ := Submodule.subset_span ⟨R'', hR''X, hd, h1X⟩
    obtain ⟨-, n, hn1⟩ := hLc R₀ hR₀V hpi
    rw [one_pow] at hn1
    have h1 : (1 : K) ∈ L R₀ := by
      rw [← (hId.at_pt ⟨subset_rfl, hV.2⟩ hL hR₀V).2.1]; exact hn1
    exact ((hPt.norm_ops vV hL hL ⟨R₀, hR₀V, hc0⟩).2.2.2.2.2.2 R₀ hR₀V hc0).2 h1
  have hnorm : ∀ w ∈ F.tube {R}, idealNorm A (pullback V₁ J₁) w ^ D₀ = w.v (g ^ D₁) := by
    intro w hw
    obtain ⟨R₁, hR₁, hc⟩ := hw.2.2
    rw [Set.mem_singleton_iff] at hR₁
    subst hR₁
    have hex : ∃ R' ∈ A, w.IsCentredAt R' := ⟨R₁, hRA, hc⟩
    rw [hPt.norm_pull vV1 vA ovA1 hJ1 hex, toFun_pow_of_mem w (hc.1 hgR) D₁]
    have hvg : w.v g = idealNorm V₀ J₀ w := by
      rw [← hPt.norm_pull vV0 vA ovA0 hJ0 hex]
      obtain ⟨⟨g', hg', he⟩, -⟩ := hPt.norm vA hRA hc (Set.finite_singleton g) (Set.singleton_nonempty g)
        (by simpa using hgR) hg
      rw [Set.mem_singleton_iff] at hg'
      subst hg'
      exact he.symm
    rw [hvg]
    have hc0 : w.IsCentredAt R₀ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen.CenterUnderDomination.isCentredAt_of_dominates hc hdR
    by_cases hz : idealNorm F.X F.π w < 1
    · obtain ⟨P, hP⟩ := hBE w ⟨hwX w hw, hz⟩
      have hz' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P < 1 := by rw [PointShadow.untiltIdealNorm_eq_idealNorm hP]; exact hz
      have hPZ : P ∈ boundaryPoints (Vp := Vp) (t := tb) F O' := by
        refine ⟨⟨?_, ?_, ⟨R₀, hR₀O, (PointShadow.isCenteredAt_iff_isCenter hP R₀).1 hc0⟩, hz'⟩, hz'⟩
        · rw [← hP.1]; exact hw.1
        · rw [← hP.1]; exact hw.2.1
      have h := hn P hPZ ((PointShadow.isCenteredAt_iff_isCenter hP R₁).1 hc)
      rwa [PointShadow.untiltIdealNorm_eq_idealNorm hP, PointShadow.untiltIdealNorm_eq_idealNorm hP] at h
    · rw [hone w hw hz V₁ W₁ J₁ hW₁ hV₁ vV1 hJ1 hJ1c (hO1.1 hR₀O),
        hone w hw hz V₀ W₀ J₀ hW₀ hV₀ vV0 hJ0 hJ0c (hO0.1 hR₀O), one_pow, one_pow]
  have hP := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.principalOfNormPowEqMonomial k hBR hFN) K j F W₂ A (pullback V₁ J₁) R (g ^ D₁) D₀ hW₂ hA hRA hpi1.1 hcos1
    (pow_mem hgR D₁) (pow_ne_zero _ hg0) (by omega) hnorm
  obtain ⟨-, -, T, hTf, -, hT⟩ := hId.at_pt hAA hpi1.1 hRA
  obtain ⟨g₁, hg₁T, hu⟩ := hP.1 T hTf hT
  exact ⟨g₁, hP.2 g₁ (by rw [hT]; exact Submodule.subset_span hg₁T) hu⟩

end
end CommonStableModel
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
