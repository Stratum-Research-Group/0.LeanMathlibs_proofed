import Foliation.Curves.LocalToGlobal.ParametersAlgebraicallyIndependent
import Foliation.Curves.LocalToGlobal.ChartRingInsideHenselisation
import Foliation.Curves.LocalToGlobal.ChartHenselisationUniversal

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

theorem coefficientFieldLifts_of_isHenselizationAt (hS : S.IsStandard) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u})
    (h8 : IsHenselizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.strictHenselization S.residueEvalKernel) : CoefficientFieldLifts S :=
  ⟨liftField_subset_O hS, res_injOn_liftField hS, isAlgebraic_residueField_over_res_liftField hS, ⟨FTaField hS, rfl⟩, ev_injOn_liftFieldAlgClosure hS, ev_surjOn_liftFieldAlgClosure_Ka hS,
    algebraicIndependent_n_liftField hS hReg, h8⟩

theorem valuationRingPreimageHenselian_of_localIndEtale (hS : S.IsStandard) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) (hEx : ExistsHenselizationOfNormalLocalDomain.{u})
    (h4 : ∀ M : Fin S.dim → ℝ, (∀ i, M i ∈ divisibleValueGroup S.residueField) →
      ∀ hle : localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel ≤ localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel,
        @Algebra.LocalIndEtale (localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel) (localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel) _ _
          (Subalgebra.inclusion hle).toRingHom.toAlgebra) :
    ValuationRingPreimageHenselian S := by
  obtain ⟨v1, v2, v3, v4, v5⟩ := w_isSemivaluation_on_Oc hS
  refine ⟨⟨coe_Oc_eq_setOf hS, isHenselianLocalAt_Oc hS⟩, v1, v2, v3, v4, v5, fun M hM => ?_⟩
  refine ⟨⟨fun s hs => valuationRingLiftAdjoinScaledParams_le_Oc hS hM hs, mem_Pw_iff_mem_span_maximal_omega hS hM⟩,
    ⟨(Ov_omega_subset_valuationRingScaledHenselization_le_Oc_isHenselianLocalAt hS hM).2.1, valuationRingScaledHenselization_isHenselizationAt hS hReg hEx hM⟩,
    scaledParamIdeal_valuationRingScaledHenselization_isPrime hS hM, mem_scaledParamIdeal_valuationRingScaledHenselization_iff_ev_eq_zero hS hM, ev_mem_normLeOneIn_of_mem_valuationRingScaledHenselization hS hM, ev_surjOn_valuationRingScaledHenselization_normLeOneIn hS hM,
    localizationAt_adjoin_coefficientFieldAndParams_le_localizationAt_valuationRingScaledHenselization hS hM, h4 M hM _, exists_ev_eq_of_mem_localizationAt_valuationRingScaledHenselization hS hM⟩

theorem R_le_valuationRingScaledHenselization_and_isHenselizationAt (hS : S.IsStandard) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) (hEx : ExistsHenselizationOfNormalLocalDomain.{u})
    (hL7 : ChartRingsRegularHenselisation S.residueField S.frame) :
    ∀ (c : TowerChart S.frame S.extendedTower), c.IsTowerChart → ∀ M : Fin S.dim → ℝ, (∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) →
      S.chartScaledHenselization c M ≤ S.valuationRingScaledHenselization M ∧
      IsHenselizationAt (Algebra.adjoin k (S.chartRing c ∪ Set.range (S.scaledParam M))) (S.chartScaledHenselization c M) S.positiveValuationSet :=
  fun c hc M hM => ⟨R_le_valuationRingScaledHenselization_of_isChart hS c hc M, R_isHenselizationAt hS hReg hEx hL7 c hc (fun i => (hM i).1)⟩

theorem chartScaledHenselizationIsRegular_of_regular_and_free (hS : S.IsStandard) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) (hEx : ExistsHenselizationOfNormalLocalDomain.{u})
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
  ⟨(R_le_valuationRingScaledHenselization_and_isHenselizationAt hS hReg hEx hL7 c hc M hM).1, (R_le_valuationRingScaledHenselization_and_isHenselizationAt hS hReg hEx hL7 c hc M hM).2,
    (hRest c hc M hM).1, (hRest c hc M hM).2⟩

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
