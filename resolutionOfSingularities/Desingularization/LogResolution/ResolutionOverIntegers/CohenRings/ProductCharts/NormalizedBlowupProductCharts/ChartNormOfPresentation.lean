import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.CoherentIdealSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace BallRepresentatives

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.chartNormPowEqSupGenerators_of_presentation_contraction_center (hβ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.ExistsStablePresentationTranslatingVars.{u}) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.ContractionLocallyFinitelyGenerated.{u}) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.LiftCenterContainsTiltCenter.{u}) : ChartNormPowEqSupGenerators.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I' hSt R hR hRZ
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties kb
  obtain ⟨Ach, hAch, hRA, hAX, T, hTA, hcos, hT⟩ :=
    hC p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy I' hSt R hR hRZ
  refine ⟨Ach, hAch, hRA, hAX, 1, T, one_pos, hTA, hcos, ?_⟩
  intro ζ z τ wb hζ hzζ hzτ hτw hwb
  rw [pow_one]
  obtain ⟨-, -, Rb, ⟨hRbA, hRbZ⟩, hcb⟩ := hwb
  have hRbX : Rb ∈ yy.tiltData.T.Fb.X := hAX hRbA
  have hv : ∀ x, wb.v x = ζ.v (yy.ib x) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.toFun_eq_toFun_comp_of_isRestriction yy.ib ζ z.1 τ wb hzζ hzτ hτw
  have hTRb : ∀ t ∈ T, t ∈ Rb := fun t ht => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.le_of_mem_pointSpace_spec hRbA (hTA t ht)
  have hidl : ∀ R' ∈ yy.A.F.X, I' R' ⊆ R' ∧ (0 : yy.A.K) ∈ I' R' :=
    fun R' hR' => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.subset_and_zero_mem_of_isCoherentIdeal yy.D hSt.1.1 hR'
  have hgood : ∀ R'' ∈ yy.A.F.X, ζ.HasCenterOn R'' →
      (∀ t ∈ T, yy.ib t ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R'' (I' R'')) ∧
      I' R'' ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R'' (yy.ib '' (T : Set yy.tiltData.Kb)) ∧ ∀ t ∈ T, yy.ib t ∈ R'' := by
    intro R'' hR'' hc
    have hin := hZ p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy ζ z τ wb hζ hzζ hzτ hτw
      Rb hRbX hcb R'' hR'' hc
    have hnu : ∀ x ∈ Rb, ¬ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb x → ¬ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R'' (yy.ib x) := by
      intro x hx hxu
      have h1 : wb.v x < 1 := ((hcb.2 x hx).2).2 hxu
      rw [hv x] at h1
      exact ((hc.2 _ (hin x hx)).2).1 h1
    obtain ⟨h1, h2⟩ := hT R'' hR'' Rb hRbA hRbZ hin hnu
    refine ⟨h1, ?_, fun t ht => hin t (hTRb t ht)⟩
    intro f hf
    have hf1 : f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R'' (I' R'') :=
      (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties.spanIn_integralClosureIdeal_eq_and_idem hB).2.2.1 (Submodule.subset_span hf)
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.integralClosureIdeal_eq_spanIn_contraction hβ hstd yy I' hSt R'' hR''] at hf1
    refine Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties.integralClosureIdeal_mono hB le_rfl ?_ hf1
    intro g hg
    rw [← (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties.spanIn_integralClosureIdeal_eq_and_idem hB).1]
    refine Submodule.span_mono ?_ hg
    rintro _ ⟨x, hx, rfl⟩
    exact h2 x hx
  obtain ⟨-, -, R0, hR0, hc0⟩ := hζ
  have hbdd : BddAbove {t | ∃ R' ∈ yy.A.F.X, ζ.HasCenterOn R' ∧ ∃ f ∈ I' R', t = ζ.v f} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨R', hR', hc, f, hf, rfl⟩
    exact (hc.2 f ((hidl _ hR').1 hf)).1
  have hne : Set.Nonempty {t | ∃ R' ∈ yy.A.F.X, ζ.HasCenterOn R' ∧ ∃ f ∈ I' R', t = ζ.v f} :=
    ⟨_, R0, hR0, hc0, 0, (hidl _ hR0).2, rfl⟩
  have hwb1 : ∀ f, (⨆ (_ : f ∈ T), wb.v f) ≤ 1 := by
    intro f
    by_cases hf : f ∈ T
    · rw [ciSup_pos hf]; exact (hcb.2 f (hTRb f hf)).1
    · rw [ciSup_neg hf, Real.sSup_empty]; exact zero_le_one
  have hM : ∀ t ∈ T, wb.v t ≤ ⨆ f ∈ T, wb.v f := by
    intro t ht
    refine le_trans (le_of_eq (ciSup_pos (f := fun _ => wb.v t) ht).symm) ?_
    exact le_ciSup (f := fun f => ⨆ (_ : f ∈ T), wb.v f)
      ⟨1, by rintro _ ⟨f, rfl⟩; exact hwb1 f⟩ t
  have hM0 : 0 ≤ ⨆ f ∈ T, wb.v f :=
    Real.iSup_nonneg fun f => Real.iSup_nonneg fun _ => wb.nonneg f
  have hS0 : 0 ≤ sSup {t | ∃ R' ∈ yy.A.F.X, ζ.HasCenterOn R' ∧ ∃ f ∈ I' R', t = ζ.v f} :=
    Real.sSup_nonneg fun t ⟨R', _, _, f, _, ht⟩ => ht ▸ ζ.nonneg f
  show sSup {t | ∃ R' ∈ yy.A.F.X, ζ.HasCenterOn R' ∧ ∃ f ∈ I' R', t = ζ.v f} = ⨆ f ∈ T, wb.v f
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro _ ⟨R'', hR'', hc, f, hf, rfl⟩
    obtain ⟨-, h2, h3⟩ := hgood R'' hR'' hc
    refine Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties.toFun_le_of_mem_integralClosureIdeal hc ?_ (hc.1 ((hidl _ hR'').1 hf)) (h2 hf) hM0 ?_
    · rintro _ ⟨t, ht, rfl⟩; exact hc.1 (h3 t ht)
    · rintro _ ⟨t, ht, rfl⟩; rw [← hv t]; exact hM t ht
  · refine Real.iSup_le (fun f => Real.iSup_le (fun hf => ?_) hS0) hS0
    obtain ⟨h1, -, h3⟩ := hgood R0 hR0 hc0
    rw [hv f]
    refine Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties.toFun_le_of_mem_integralClosureIdeal hc0 (fun g hg => hc0.1 ((hidl _ hR0).1 hg))
      (hc0.1 (h3 f hf)) (h1 f hf) hS0 ?_
    intro g hg
    exact le_csSup hbdd ⟨R0, hR0, hc0, g, hg, rfl⟩

end BallRepresentatives

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
