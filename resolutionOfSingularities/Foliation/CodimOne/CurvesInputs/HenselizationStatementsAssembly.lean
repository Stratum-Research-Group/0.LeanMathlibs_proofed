import Foliation.CodimOne.CurvesInputs.ParametersAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.HenselizedChartRingInAM
import Foliation.CodimOne.CurvesInputs.ChartRingIsHenselization
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.LocalizationAtEvaluationKernel
import Foliation.CodimOne.CurvesInputs.EvaluationKernelPrimeAndSurjective
import Foliation.CodimOne.CurvesInputs.HenselianRingGeneratedByOmega
import Foliation.CodimOne.CurvesInputs.MonomialsAndValuationRingAdjoinOmega
import Foliation.CodimOne.CurvesInputs.HenselianHullInStrictHenselization
import Foliation.CodimOne.CurvesInputs.NormBallHenselian
import Foliation.CodimOne.CurvesInputs.EvSurjectiveOnFTa
import Foliation.CodimOne.CurvesInputs.EvAndResElementary
import Foliation.CodimOne.CurvesInputs.TowerCoordinatesAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.AMIsHenselization
import Foliation.CodimOne.CurvesInputs.PolynomialsOverValuationRingNormal
import Foliation.CodimOne.CurvesInputs.HenselianHullIsHenselization
import Foliation.CodimOne.CurvesInputs.LocalizationAtNormBallIdeal

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

theorem coefficientFieldLifts_of_isHenselizationAt_of_isStdRg (hS : S.IsStandardRings) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u})
    (h8 : IsHenselizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.strictHenselization S.residueEvalKernel) : CoefficientFieldLifts S :=
  ⟨ft_subset_O_of_isStdRg hS, res_injOn_liftField_of_isStdRg hS, isAlgebraic_residueField_over_res_liftField_of_isStdRg hS, ⟨FTaField_of_isStdRg hS, rfl⟩, ev_injOn_liftFieldAlgClosure_of_isStdRg hS, ev_surjOn_liftFieldAlgClosure_Ka_of_isStdRg hS,
    algebraicIndependent_param_liftField_of_isStdRg hS hReg, h8⟩

theorem valuationRingPreimageHenselian_of_localIndEtale_of_isStdRg (hS : S.IsStandardRings) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) (hEx : ExistsHenselizationOfNormalLocalDomain.{u})
    (h4 : ∀ M : Fin S.dim → ℝ, (∀ i, M i ∈ divisibleValueGroup S.residueField) →
      ∀ hle : localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel ≤ localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel,
        @Algebra.LocalIndEtale (localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel) (localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel) _ _
          (Subalgebra.inclusion hle).toRingHom.toAlgebra) :
    ValuationRingPreimageHenselian S := by
  obtain ⟨v1, v2, v3, v4, v5⟩ := w_semivaluation_nonneg_pos_on_Oc_of_isStdRg hS
  refine ⟨⟨coe_Oc_eq_norm_ev_le_one_of_isStdRg hS, isHenselianLocalAt_Oc_Pw_of_isStdRg hS⟩, v1, v2, v3, v4, v5, fun M hM => ?_⟩
  refine ⟨⟨fun s hs => valuationRingLiftAdjoinScaledParams_le_Oc_of_isStdRg hS hM hs, mem_Pw_iff_mem_span_maximal_Ov_omega_of_isStdRg hS hM⟩,
    ⟨(generators_subset_valuationRingScaledHenselization_le_Oc_isHenselianLocalAt_of_isStdRg hS hM).2.1, isHenselizationAt_valuationRingLiftAdjoinScaledParams_valuationRingScaledHenselization_of_isStdRg hS hReg hEx hM⟩,
    scaledParamIdeal_valuationRingScaledHenselization_isPrime_of_isStdRg hS hM, mem_scaledParamIdeal_valuationRingScaledHenselization_iff_ev_eq_zero_of_isStdRg hS hM, ev_mem_normLeOneIn_of_mem_valuationRingScaledHenselization_of_isStdRg hS hM, exists_mem_valuationRingScaledHenselization_ev_eq_of_mem_normLeOneIn_of_isStdRg hS hM,
    localizationAt_adjoin_coefficientFieldAndParams_le_localizationAt_valuationRingScaledHenselization_of_isStdRg hS hM, h4 M hM _, exists_mem_localizationAt_adjoin_coefficientFieldAndParams_ev_sub_eq_zero_of_isStdRg hS hM⟩

theorem r_le_valuationRingScaledHenselization_and_isHenselizationAt_of_isStdRg (hS : S.IsStandardRings) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) (hEx : ExistsHenselizationOfNormalLocalDomain.{u})
    (hL7 : ChartRingsRegularHenselisation S.residueField S.frame) :
    ∀ (c : TowerChart S.frame S.extendedTower), c.IsTowerChart → ∀ M : Fin S.dim → ℝ, (∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) →
      S.chartScaledHenselization c M ≤ S.valuationRingScaledHenselization M ∧
      IsHenselizationAt (Algebra.adjoin k (S.chartRing c ∪ Set.range (S.scaledParam M))) (S.chartScaledHenselization c M) S.positiveValuationSet :=
  fun c hc M hM => ⟨r_le_valuationRingScaledHenselization_of_isStdRg hS c hc M, isHenselizationAt_adjoin_chartRing_omega_R_of_isStdRg hS hReg hEx hL7 c hc (fun i => (hM i).1)⟩

theorem chartScaledHenselizationIsRegular_of_regular_of_isStdRg (hS : S.IsStandardRings) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) (hEx : ExistsHenselizationOfNormalLocalDomain.{u})
    (hL7 : ChartRingsRegularHenselisation S.residueField S.frame)
    (hRest : ∀ (c : TowerChart S.frame S.extendedTower), c.IsTowerChart → ∀ M : Fin S.dim → ℝ, (∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) →
      (∃ _ : IsRegularLocalRing (S.chartScaledHenselization c M),
        Ideal.span {a : S.chartScaledHenselization c M | (∃ i, (a : E) = S.chartMonomialCoord c i) ∨ (∃ p, (a : E) = S.residueEvalInv (c.normalizedCoord p)) ∨
          ∃ i, (a : E) = S.scaledParam M i} = IsLocalRing.maximalIdeal (S.chartScaledHenselization c M) ∧
        ringKrullDim (S.chartScaledHenselization c M) = ((S.frame.valueRank + Fintype.card S.extendedTower.Index + S.dim : ℕ) : WithBot ℕ∞)) ∧
      ∃ θ : (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) ⊕ Fin S.dim → Derivation k E E,
        (∀ e, θ e ∈ S.chartLogDerivations c M) ∧
        (∀ e e', S.ActsAsDualCoordinate c M θ e e') ∧
        ∀ V ∈ S.chartLogDerivations c M, ∃ g : (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) ⊕ Fin S.dim → E,
          (∀ e, g e ∈ S.chartScaledHenselization c M) ∧ V = ∑ e, g e • θ e) :
    ChartScaledHenselizationIsRegular S := fun c hc M hM =>
  ⟨(r_le_valuationRingScaledHenselization_and_isHenselizationAt_of_isStdRg hS hReg hEx hL7 c hc M hM).1, (r_le_valuationRingScaledHenselization_and_isHenselizationAt_of_isStdRg hS hReg hEx hL7 c hc M hM).2,
    (hRest c hc M hM).1, (hRest c hc M hM).2⟩

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
