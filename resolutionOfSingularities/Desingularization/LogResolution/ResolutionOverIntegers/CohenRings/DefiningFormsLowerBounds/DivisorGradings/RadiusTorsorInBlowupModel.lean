import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.RadiusTorsorHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution  Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint 
universe u

variable (Λ : Type u) [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] (p : ℕ) [Fact p.Prime] {e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.radiusTorsorInBlowupModel (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (s : Fin e → Λ) (φ : Λ →+* Λ) (hb : ChartAxioms Λ) (hgr : GradingProperties Λ) (hv : VarietyProperties Λ) (hm : ModelProperties Λ) (hk : KrullDomainProperty Λ) (hnf : NormalizationFinite Λ)
    (hni : NormalizationInvariant Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) : RadiusTorsorInBlowupModel Λ p κ red s t φ := by
  intro _ K K₂ _ _ _ _ _ _ _ _ j F F₂ r₀ T J V hRad hTH hr hJ hVo hVinv
  have hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R := fun R hR => by
    obtain ⟨⟨m, -, hm⟩, -⟩ := hTH.2.2.2.2.2 R hR
    exact ⟨m, hm⟩
  obtain ⟨heq, -⟩ := torsorOpenInPulledModel hb hgr hv hm hk hnf hI hN F F₂ V J r₀ T hJ hVo hVinv hPr hr hRad
  have hsub : radiusTorsorOfIdeals F.G V (pullback F.X F.π) unitIdeal r₀ T ⊆ normalizedBlowup F₂.X (pullToExtension F.X J) := fun R' h => by
    have h' : R' ∈ radiusTorsor F V r₀ T := h
    rw [heq] at h'
    exact h'.1
  obtain ⟨hTt, hTK, hX₂, hπ₂, -, hK, hT, -⟩ := hRad
  obtain ⟨hJi, hJinv, hJc⟩ := id hJ
  refine ⟨?_, hsub, ?_⟩
  · have hHX := radiusTorsorHypotheses_space hv hm hI F hr hPr
    have htr := radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty (k := Λ) hb hk
    have loc : ∀ R' ∈ F₂.X, ∃ A S, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ F₂.G.IsHomogeneous A ∧ R' ∈ spec A ∧ IsGeneratedOn A (pullToExtension F.X J) S ∧
        (∀ f ∈ S, IsHomogeneous F₂.G f) ∧ ∃ f ∈ S, f ≠ 0 := by
      intro R' hR'
      rw [hX₂] at hR'
      obtain ⟨A₁, p₁, p₂, hD₁, hR₁s⟩ := hR'
      have hR₀ : comapBase (K := K) R' ∈ spec A₁ :=
        htr K j F F.X F.X F.π unitIdeal r₀ hHX K₂ T hTt hTK R' ⟨A₁, p₁, p₂, hD₁, hR₁s⟩ A₁ p₁ p₂ hD₁ hR₁s
      obtain ⟨A₀, n₁, n₂, hD₀, hRA₀⟩ :=
        RadiusTorsor.radiusTorsorChartsCover_of_gradingProperties (k := Λ) hb hgr K j F F.X F.X F.π unitIdeal r₀ hHX _ (hD₁.2.2.1 hR₀)
      obtain ⟨S, -, hSg, hSh, hS0, hSne⟩ := hI.inv_fin hJi hJinv hD₀.1 hD₀.2.1 hD₀.2.2.1
      have hR'C := LaurentAdjoin.mem_spec_radiusTorsorChart_of_comapBase_mem_spec hb hk hnf hHX hTt hTK hD₁ hD₀ hR₁s hRA₀
      obtain ⟨-, -, -, -, -, -, -, -, -, hND, hMono⟩ := id hHX
      obtain ⟨h₁, h₂, -, -⟩ := RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD₀ (hb.top hD₀.1.2.1)
      have hq : n₁ / n₂ ∈ A₀ := hb.mem_local.2 (fun R hR => (RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD₀ hR).2.2.1)
      obtain ⟨hC, hCi⟩ := isNormalAffineChart_and_isHomogeneous_radiusTorsorChart hgr hnf hni hK hT hTK hD₀.1 hD₀.2.1 hD₀.2.2.2.2.2.1 hD₀.2.2.2.2.2.2.1
        h₁ h₂ hr hq
      refine ⟨_, algebraMap K K₂ '' S, hC, hCi, hR'C, ⟨?_, fun R'' hR'' => ?_⟩, ?_, ?_⟩
      · rintro _ ⟨f, hf, rfl⟩
        exact RadiusTorsor.mapToExtensionField_le_radiusTorsorChart A₀ n₁ n₂ r₀ T ⟨f, hSg.1 hf, rfl⟩
      · have hRA := htr K j F F.X F.X F.π unitIdeal r₀ hHX K₂ T hTt hTK R'' ⟨A₀, n₁, n₂, hD₀, hR''⟩ A₀ n₁ n₂ hD₀ hR''
        have hRX := hD₀.2.2.1 hRA
        have hloc : IsLocalSubalgebra (comapBase (K := K) R'') := (hb.spec_iff.1 hRA).1
        exact ToricExtensionNormalizedBlowup.pullToExtension_eq_of_dominates_unique hRX (RadiusTorsor.dominates_refl _)
          (fun R₃ hR₃ hd₃ => hv.dom_eq F.var hR₃ hRX hloc hd₃ (RadiusTorsor.dominates_refl _)) (hSg.2 _ hRA)
      · rintro _ ⟨f, hf, rfl⟩
        obtain ⟨l, hl⟩ := hSh f hf
        exact ⟨_, hK l f hl⟩
      · obtain ⟨s, hs⟩ := hSne
        exact ⟨_, ⟨s, hs, rfl⟩, (map_ne_zero _).2 (hS0 s hs)⟩
    refine ⟨hI.loc (fun R' hR' => ?_), hI.inv_loc (fun R' hR' => ?_), ?_⟩
    · obtain ⟨A, S, hA, -, hRA, hg, -, hne⟩ := loc R' hR'
      exact ⟨A, S, hA, hRA, hg, hne⟩
    · obtain ⟨A, S, hA, hAi, hRA, hg, hh, -⟩ := loc R' hR'
      exact ⟨A, S, hA, hAi, hRA, hg, hh⟩
    · intro R' _ x hx
      refine spanIn_subset_radical_of_subset ?_ hx
      rintro f ⟨R, hR, hd, hf⟩
      rw [hπ₂ R hR] at hf
      have hf' := RadiusTorsor.spanIn_mono hd.1 subset_rfl hf
      refine spanIn_subset_radical_of_subset ?_ hf'
      rintro _ ⟨g, ⟨R₀, hR₀, hd₀, hg⟩, rfl⟩
      have hd' : Dominates (comapBase (K := K) R') R₀ := RadiusTorsor.dominates_trans (dominates_comapBase hd) hd₀
      obtain ⟨hgR, n, hn⟩ := hJc R₀ hR₀ hg
      refine ⟨hd'.1 hgR, n, ?_⟩
      rw [← map_pow]
      refine RadiusTorsor.spanIn_mono le_rfl ?_ (algebraMap_mem_spanIn_image hd'.1 hn)
      rintro _ ⟨y, hy, rfl⟩
      exact Submodule.subset_span ⟨y, ⟨R₀, hR₀, hd', hy⟩, rfl⟩
  · rcases V.eq_empty_or_nonempty with hVe | hVne
    · subst hVe
      rintro R' ⟨A, m₁, m₂, hD, -⟩
      exact (hD.2.2.1 (hb.top hD.1.2.1)).elim
    · have hHV := radiusTorsorHypotheses_normalizedBlowup_of_isOpenSubspace hb hv hm hI hN F hr hPr hJ hVo hVne hVinv
      rintro R' ⟨A, m₁, m₂, hD, hR'⟩
      obtain ⟨-, -, -, -, -, -, -, -, -, hND, hMono⟩ := id hHV
      obtain ⟨h₁, h₂, -, -⟩ := RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD (hb.top hD.1.2.1)
      have hq : m₁ / m₂ ∈ A := hb.mem_local.2 (fun R hR => (RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD hR).2.2.1)
      obtain ⟨hC, hCi⟩ := isNormalAffineChart_and_isHomogeneous_radiusTorsorChart hgr hnf hni hK hT hTK hD.1 hD.2.1 hD.2.2.2.2.2.1 hD.2.2.2.2.2.2.1
        h₁ h₂ hr hq
      exact ⟨_, hC, hCi, hR', fun R'' h => ⟨A, m₁, m₂, hD, h⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
