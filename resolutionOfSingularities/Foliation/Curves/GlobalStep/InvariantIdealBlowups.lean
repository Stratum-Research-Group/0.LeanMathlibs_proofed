import Foliation.Curves.GlobalStep.InvariantIdealsSumProduct

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep
open scoped Pointwise

universe u

theorem isInvariant_add_mul (hRef : ChartsHaveCommonRefinement.{u}) {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
    {D : Derivation k K K} {X W V : Model k K} (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V)
    {c₁ c₂ : IdealSheaf k K} (hc₁ : IsCosupportedInNonGoodLocus D X V c₁) (hc₂ : IsCosupportedInNonGoodLocus D X V c₂) (hi₁ : IsInvariantIdeal D X W V c₁)
    (hi₂ : IsInvariantIdeal D X W V c₂) :
    IsInvariantIdeal D X W V (addIdeal c₁ c₂) ∧ IsInvariantIdeal D X W V (mulIdeal c₁ c₂) := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have common : ∀ R ∈ V, ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra k L) (_ : IsScalarTower k K L)
      (ch : KummerChart D X W V L), R ∈ spec ch.A ∧ ∃ (d₁ d₂ : Ideal ch.A') (S₁ S₂ : Set K),
        IsDerivationStable ch.δ d₁ ∧ IsDerivationStable ch.δ d₂ ∧ IsGeneratedOn ch.A c₁ S₁ ∧ IsGeneratedOn ch.A c₂ S₂ ∧
        (∀ O : Subalgebra k L, IsValuationSubalgebra O → ch.A' ≤ O →
          Submodule.span O (idealCarrier d₁) = Submodule.span O (algebraMap K L '' S₁)) ∧
        (∀ O : Subalgebra k L, IsValuationSubalgebra O → ch.A' ≤ O →
          Submodule.span O (idealCarrier d₂) = Submodule.span O (algebraMap K L '' S₂)) := by
    intro R hR
    obtain ⟨L₁, _, _, _, _, ch₁, hR₁, c₁', hst₁, hsame₁⟩ := (isInvariant_iff_isInvariantIdealExponentOne k K D X W V c₁).1 hi₁ R hR
    obtain ⟨L₂, _, _, _, _, ch₂, hR₂, c₂', hst₂, hsame₂⟩ := (isInvariant_iff_isInvariantIdealExponentOne k K D X W V c₂).1 hi₂ R hR
    obtain ⟨L, _, _, _, _, ch, hRch, hsub₁, hsub₂, ⟨ι₁, hι₁, u₁, hu₁, -, -, hδ₁⟩, ⟨ι₂, hι₂, u₂, hu₂, -, -, hδ₂⟩⟩ :=
      hRef k K D X W V hX hW hV R hR L₁ ch₁ L₂ ch₂ hR₁ hR₂
    obtain ⟨d₁, hd₁, S₁, hS₁, hsp₁⟩ := exists_dStable_ideal_on_refined_chart hX hW hV ch₁ ch hsub₁ ι₁ hι₁ hu₁ hδ₁ hc₁ c₁' hst₁ hsame₁
    obtain ⟨d₂, hd₂, S₂, hS₂, hsp₂⟩ := exists_dStable_ideal_on_refined_chart hX hW hV ch₂ ch hsub₂ ι₂ hι₂ hu₂ hδ₂ hc₂ c₂' hst₂ hsame₂
    exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ch, hRch, d₁, d₂, S₁, S₂, hd₁, hd₂,
      hS₁, hS₂, hsp₁, hsp₂⟩
  constructor
  · rw [isInvariant_iff_isInvariantIdealExponentOne]
    intro R hR
    obtain ⟨L, _, _, _, _, ch, hRch, d₁, d₂, S₁, S₂, hd₁, hd₂, hS₁, hS₂, hsp₁, hsp₂⟩ := common R hR
    refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ch, hRch, d₁ ⊔ d₂,
      isDerivationStable_sup ch.δ hd₁ hd₂, ?_⟩
    unfold PowSameIntegralClosure; rw [pow_one]
    apply icl_eq_of_span_eq_valuationRings
    intro O hO hAO
    rw [span_idealCarrier_sup, hsp₁ O hO hAO, hsp₂ O hO hAO, kummerChart_span_ext_eq ch (isGeneratedOn_addIdeal hS₁ hS₂) hAO,
      Set.image_union, Submodule.span_union]
  · rw [isInvariant_iff_isInvariantIdealExponentOne]
    intro R hR
    obtain ⟨L, _, _, _, _, ch, hRch, d₁, d₂, S₁, S₂, hd₁, hd₂, hS₁, hS₂, hsp₁, hsp₂⟩ := common R hR
    refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ch, hRch, d₁ * d₂,
      isDerivationStable_mul ch.δ hd₁ hd₂, ?_⟩
    unfold PowSameIntegralClosure; rw [pow_one]
    apply icl_eq_of_span_eq_valuationRings
    intro O hO hAO
    rw [span_idealCarrier_mul, hsp₁ O hO hAO, hsp₂ O hO hAO, kummerChart_span_ext_eq ch (isGeneratedOn_mulIdeal hS₁ hS₂) hAO,
      Set.image_mul, Submodule.span_mul_span]

theorem invariantIdealBasicProperties_of_chartRefine (hSp : ChartsWithGeneratorCover.{u}) (hEx : KummerChartExists.{u}) (hRef : ChartsHaveCommonRefinement.{u}) : InvariantIdealBasicProperties.{u} := by
  intro k K _ _ _ _ D X W V hX hW hV
  exact ⟨fun c _ => isInvariant_iff_isInvariantIdealExponentOne k K D X W V c,
    fun c hc hp => isInvariant_of_principal (existsChartInNeighborhood_of_spread hSp hEx) hX hW hV hc hp,
    fun c₁ c₂ hc₁ hc₂ hi₁ hi₂ => isInvariant_add_mul hRef hX hW hV hc₁ hc₂ hi₁ hi₂⟩

theorem closureIdealBlowupIsModel_holds : ClosureIdealBlowupIsModel.{u} := closureIdealBlowupIsModel

theorem blowupOfInvariantIdealPreGood_of_chartIdealCentreExtends' (hCE : ChartIdealCentreExtends.{u}) : BlowupOfInvariantIdealPreGood.{u} := blowupOfInvariantIdealPreGood_of_chartIdealCentreExtends hCE

end Foliation.Curves.GlobalStep
