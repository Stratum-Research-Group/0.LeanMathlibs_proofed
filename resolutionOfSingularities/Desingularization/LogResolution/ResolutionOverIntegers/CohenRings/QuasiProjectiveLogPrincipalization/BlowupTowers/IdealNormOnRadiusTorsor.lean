import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorBallLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BoundaryNormOfUntiltRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TowerNormCongruence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.RestrictionToBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.NormBoundOnTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.BaseDomination end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.BaseDomination

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.idealNormEqOnRadiusTorsor : IdealNormEqOnRadiusTorsor Λ p κ red s t φ := by
  intro K K₂ _ _ _ _ _ _ _ _ j F F₂ O _ _ _ Vp hprem V T r₀ mm If Q Q' hVd _ _ _ _ _ _ _ hIf hres hcQ'
  have hB : FrobeniusLiftBase Λ p κ red s t φ := hprem.1
  have hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB
  haveI : IsDomain Λ := hB.isDomain
  haveI : IsNoetherianRing Λ := hB.isNoetherianRing_of_frobeniusLiftBase
  haveI : CharZero Λ := hB.charZero
  haveI : Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ) := ⟨BlowupFoundationsOfFrobeniusLift.normalizationFinite Λ hB hFN⟩
  have hVr := BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB
  have hI := BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB
  have hM := BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN
  have hcy : UntiltFieldIsValued Vp := hprem.2.2.2.2.1
  have hXv : IsNormalVariety F.X := (hM.var (hM.self F).1).1
  have hXo : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => hVr.pt hXv hR⟩
  obtain ⟨R', hR'mem, hcR'⟩ := hcQ'
  have hR' := hR'mem
  obtain ⟨R'', hR'', j0, hj0, hne, baseChart, hA0, hsp, hd'⟩ := hR'
  have hR2 : ∃ A m₁ m₂, IsRadiusTorsorChartData F.G V (StablePrincipalization.frameBoundaryIdeal F) unitIdeal A m₁ m₂ ∧ R'' ∈ spec (radiusTorsorChart A m₁ m₂ r₀ T) := hR''
  obtain ⟨A, m₁, m₂, hD, hRB⟩ := hR2
  obtain ⟨⟨W, hWm, hVW⟩, -⟩ := hVd
  have hWv : IsNormalVariety W := (hM.var hWm).1
  have hWo : LiesOver W F.X := (hM.var hWm).2.2.1.1
  obtain ⟨RA, hRA, hdA, -⟩ := HomogeneousChartUnion.pullToExtension_eq_spanIn_image hWv (hD.2.2.1.trans hVW.1)
    (fun a ha => HomogeneousChartUnion.algebraMap_mem_radiusTorsorChart (m₁ := m₁) (m₂ := m₂) (r := r₀) (T := T) ha) hRB If
  have hRAV : RA ∈ V := hD.2.2.1 hRA
  have hcQ'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q' R'' := OrderReductionCongr.isCenter_of_dominates hcR' hd'
  have hcA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q RA := UntiltRestriction.isCenter_of_untiltRestrictsTo_of_dominates hres hcQ'' hdA
  obtain ⟨R₀, hR₀, hd0⟩ := hWo RA (hVW.1 hRAV)
  have hc0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R₀ := OrderReductionCongr.isCenter_of_dominates hcA hd0
  obtain ⟨w, hw⟩ : ∃ w : LocalSeminorm Λ K, Q.LiesOver w := ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm hcy Q, rfl, fun _ => rfl⟩
  have huniq : ∀ R₁ ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R₁ → R₁ = R₀ := fun R₁ h1 hc1 =>
    (BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB).cen_uniq hXv h1 hR₀ ((TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hw R₁).1 hc1) ((TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hw R₀).1 hc0)
  obtain ⟨hsub0, -, Tg, hTf, ⟨g0, hg0T, -⟩, hIT⟩ := hI.at_pt hXo hIf hR₀
  have hTR : Tg ⊆ R₀ := fun x hx => hsub0 (by rw [hIT]; exact Submodule.subset_span hx)
  obtain ⟨⟨gm, hgmT, hgm⟩, hmax⟩ :=
    (BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB).norm hXv hR₀ ((TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hw R₀).1 hc0) hTf ⟨g0, hg0T⟩ hTR hIT
  have hmaxQ : ∀ f ∈ If R₀, Q.seminorm f ≤ Q.seminorm gm := fun f hf => by
    rw [← hw.2 f, ← hw.2 gm]; exact (hmax f hf).trans hgm.le
  have hgmI : gm ∈ If R₀ := by rw [hIT]; exact Submodule.subset_span hgmT
  have hM0 : 0 ≤ Q.seminorm gm := JacobianCriterion.RestrictionToBase.toFun_nonneg Q gm
  have hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (pullback F.X If) Q = Q.seminorm gm := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
    refine IsGreatest.csSup_eq ⟨⟨RA, hRAV, hcA, gm, ?_, rfl⟩, ?_⟩
    · exact Submodule.subset_span ⟨R₀, hR₀, hd0, hgmI⟩
    · rintro t ⟨R, -, hcR, f, hf, rfl⟩
      have hS : {g | ∃ R₁ ∈ F.X, Dominates R R₁ ∧ g ∈ If R₁} ⊆ (R : Set K) := by
        rintro g ⟨R₁, h1, hd1, hg⟩
        exact hd1.1 (EmptyNormSphere.subset_of_isCoherentIdeal hXv hIf h1 hg)
      rcases JacobianCriterion.RestrictionToBase.toFun_le_of_mem_spanIn hcy hcR hS f hf with h | ⟨s, ⟨R₁, h1, hd1, hs⟩, hle⟩
      · exact h.trans hM0
      · rw [huniq R₁ h1 (OrderReductionCongr.isCenter_of_dominates hcR hd1)] at hs
        exact hle.trans (hmaxQ s hs)
  have hdd : Dominates (comapBase (K := K) R') R₀ :=
    StableBlowupLevel.dominates_trans (StableBlowupLevel.dominates_trans (BaseDomination.dominates_comapBase hd') hdA) hd0
  have hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (normalizedBlowup (StablePrincipalization.radiusTorsor F V r₀ T) mm) (pullToExtension F.X If) Q' = Q.seminorm gm := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
    refine IsGreatest.csSup_eq ⟨⟨R', hR'mem, hcR', algebraMap K K₂ gm, ?_, UntiltRestriction.seminorm_eq_of_untiltRestrictsTo hres gm⟩, ?_⟩
    · exact Submodule.subset_span ⟨gm, ⟨R₀, hR₀, hdd, hgmI⟩, rfl⟩
    · rintro t ⟨R, -, hcR, f, hf, rfl⟩
      have hS : (algebraMap K K₂) '' {g | ∃ R₁ ∈ F.X, Dominates (comapBase (K := K) R) R₁ ∧ g ∈ If R₁} ⊆
          (R : Set K₂) := by
        rintro _ ⟨g, ⟨R₁, h1, hd1, hg⟩, rfl⟩
        exact hd1.1 (EmptyNormSphere.subset_of_isCoherentIdeal hXv hIf h1 hg)
      rcases JacobianCriterion.RestrictionToBase.toFun_le_of_mem_spanIn hcy hcR hS f hf with h | ⟨_, ⟨s, ⟨R₁, h1, hd1, hs⟩, rfl⟩, hle⟩
      · exact h.trans hM0
      · rw [huniq R₁ h1 (UntiltRestriction.isCenter_of_untiltRestrictsTo_of_dominates hres hcR hd1)] at hs
        rw [← UntiltRestriction.seminorm_eq_of_untiltRestrictsTo hres s] at hle
        exact hle.trans (hmaxQ s hs)
  rw [hL, hR]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
