import Foliation.CodimOne.CurvesInputs.ChartVariablesPolynomialAlgebra
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.ChartRingMembership
import Foliation.CodimOne.CurvesInputs.ChartRingEvaluationKernel
import Foliation.CodimOne.CurvesInputs.LiftedRationalFunctionField
import Foliation.CodimOne.CurvesInputs.LiftedChartCoordinates
import Foliation.CodimOne.CurvesInputs.LiftedCenterConjugates
import Foliation.CodimOne.CurvesInputs.LiftedMonomialsInSetting
import Foliation.CodimOne.CurvesInputs.LocalizationAtEvaluationKernel
import Foliation.CodimOne.CurvesInputs.EvaluationKernelPrimeAndSurjective
import Foliation.CodimOne.CurvesInputs.HenselianRingGeneratedByOmega
import Foliation.CodimOne.CurvesInputs.MonomialsAndValuationRingAdjoinOmega
import Foliation.CodimOne.CurvesInputs.HenselianHullInStrictHenselization
import Foliation.CodimOne.CurvesInputs.NormBallHenselian
import Foliation.CodimOne.CurvesInputs.ParametersAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.EvSurjectiveOnFTa
import Foliation.CodimOne.CurvesInputs.EvAndResElementary
import Foliation.CodimOne.CurvesInputs.TowerCoordinatesAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.ChartRingIsHenselization
import Foliation.CodimOne.CurvesInputs.AMIsHenselization
import Foliation.CodimOne.CurvesInputs.PolynomialsOverValuationRingNormal
import Foliation.CodimOne.CurvesInputs.HenselianHullIsHenselization
import Foliation.CodimOne.CurvesInputs.LocalizationAtNormBallIdeal
import Foliation.CodimOne.CurvesInputs.HenselizedChartRingInAM
import Foliation.CodimOne.CurvesInputs.HenselizationStatementsAssembly
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase StrictHenselianSetting IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

section Loc

variable (hS : S.IsStandardRings) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u})
  {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.chartVariablesAevalToClW : MvPolynomial (CodimOne.CurvesInputs.ChartVariableIndex S) (CodimOne.CurvesInputs.liftedRationalFunctionField S) →+* localizationAtPw_of_isStdRg hS (CodimOne.CurvesInputs.chartVariablesAlgebra S c M) (CodimOne.CurvesInputs.chartVariablesAlgebra_le_Oc_of_isStdRg hS h7 hc hM) :=
  (toLocalizationAtPw_of_isStdRg hS (CodimOne.CurvesInputs.chartVariablesAlgebra_le_Oc_of_isStdRg hS h7 hc hM)).comp (CodimOne.CurvesInputs.chartVariablesAevalToAlgebra S c M)

@[simp] theorem _root_.Foliation.CodimOne.CurvesInputs.coe_chartVariablesAevalToClW (p : MvPolynomial (CodimOne.CurvesInputs.ChartVariableIndex S) (CodimOne.CurvesInputs.liftedRationalFunctionField S)) :
    ((CodimOne.CurvesInputs.chartVariablesAevalToClW hS h7 hc hM p : localizationAtPw_of_isStdRg hS (CodimOne.CurvesInputs.chartVariablesAlgebra S c M) (CodimOne.CurvesInputs.chartVariablesAlgebra_le_Oc_of_isStdRg hS h7 hc hM)) : E) = CodimOne.CurvesInputs.chartVariablesAeval S c M p := rfl

include hL1 hReg in

theorem _root_.Foliation.CodimOne.CurvesInputs.isLocalization_atPrime_ker_constantCoeff_ClW_of_isStdRg :
    @IsLocalization.AtPrime _ _ (localizationAtPw_of_isStdRg hS (CodimOne.CurvesInputs.chartVariablesAlgebra S c M) (CodimOne.CurvesInputs.chartVariablesAlgebra_le_Oc_of_isStdRg hS h7 hc hM)) _ (CodimOne.CurvesInputs.chartVariablesAevalToClW hS h7 hc hM).toAlgebra
      (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (CodimOne.CurvesInputs.ChartVariableIndex S) (CodimOne.CurvesInputs.liftedRationalFunctionField S) →+* CodimOne.CurvesInputs.liftedRationalFunctionField S)) _ := by
  letI := (CodimOne.CurvesInputs.chartVariablesAevalToClW hS h7 hc hM).toAlgebra
  have hinj : Function.Injective (CodimOne.CurvesInputs.chartVariablesAeval S c M) := CodimOne.CurvesInputs.algebraicIndependent_chartVariables_over_liftedRationalFunctionField_of_isStdRg hS hL1 h7 hReg hc hM
  rw [IsLocalization.AtPrime, isLocalization_iff]
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} h => ?_⟩
  · have hy : MvPolynomial.constantCoeff (y : MvPolynomial (CodimOne.CurvesInputs.ChartVariableIndex S) (CodimOne.CurvesInputs.liftedRationalFunctionField S)) ≠ 0 := y.2
    have hyP : CodimOne.CurvesInputs.chartVariablesAeval S c M y ∉ S.positiveValuationSet := fun h => hy ((CodimOne.CurvesInputs.chartVariablesAeval_mem_Pw_iff_constantCoeff_eq_zero_of_isStdRg hS h7 hc hM _).1 h)
    have hy0 := ne_zero_of_not_mem_Pw_of_isStdRg hS hyP
    have hinv : (CodimOne.CurvesInputs.chartVariablesAeval S c M y)⁻¹ ∈ localizationAtPw_of_isStdRg hS (CodimOne.CurvesInputs.chartVariablesAlgebra S c M) (CodimOne.CurvesInputs.chartVariablesAlgebra_le_Oc_of_isStdRg hS h7 hc hM) :=
      ⟨1, (CodimOne.CurvesInputs.chartVariablesAlgebra S c M).one_mem, _, ⟨y, rfl⟩, hyP, by rw [one_div]; rfl⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
    show CodimOne.CurvesInputs.chartVariablesAeval S c M y * (CodimOne.CurvesInputs.chartVariablesAeval S c M y)⁻¹ = 1
    exact mul_inv_cancel₀ hy0
  · obtain ⟨a, ⟨P, hP⟩, b, ⟨Q, hQ⟩, hbP, hz⟩ := z.2
    have hQc : MvPolynomial.constantCoeff Q ≠ 0 := fun h =>
      hbP (by rw [← hQ]; exact (CodimOne.CurvesInputs.chartVariablesAeval_mem_Pw_iff_constantCoeff_eq_zero_of_isStdRg hS h7 hc hM Q).2 h)
    refine ⟨(P, ⟨Q, hQc⟩), Subtype.ext ?_⟩
    show (z : E) * CodimOne.CurvesInputs.chartVariablesAeval S c M Q = CodimOne.CurvesInputs.chartVariablesAeval S c M P
    change CodimOne.CurvesInputs.chartVariablesAeval S c M P = a at hP
    change CodimOne.CurvesInputs.chartVariablesAeval S c M Q = b at hQ
    rw [hz, hP, hQ, div_mul_cancel₀ _ (ne_zero_of_not_mem_Pw_of_isStdRg hS hbP)]
  · have h' : CodimOne.CurvesInputs.chartVariablesAeval S c M x = CodimOne.CurvesInputs.chartVariablesAeval S c M y := congrArg Subtype.val h
    rw [hinj h']
    exact ⟨1, rfl⟩

include hL1 hReg in

theorem _root_.Foliation.CodimOne.CurvesInputs.isRegularLocalRing_isIntegrallyClosed_ClW_of_isStdRg :
    ∃ _ : IsRegularLocalRing (localizationAtPw_of_isStdRg hS (CodimOne.CurvesInputs.chartVariablesAlgebra S c M) (CodimOne.CurvesInputs.chartVariablesAlgebra_le_Oc_of_isStdRg hS h7 hc hM)),
      IsIntegrallyClosed (localizationAtPw_of_isStdRg hS (CodimOne.CurvesInputs.chartVariablesAlgebra S c M) (CodimOne.CurvesInputs.chartVariablesAlgebra_le_Oc_of_isStdRg hS h7 hc hM)) ∧
      maximalIdeal (localizationAtPw_of_isStdRg hS (CodimOne.CurvesInputs.chartVariablesAlgebra S c M) (CodimOne.CurvesInputs.chartVariablesAlgebra_le_Oc_of_isStdRg hS h7 hc hM)) =
        Ideal.span ((CodimOne.CurvesInputs.chartVariablesAevalToClW hS h7 hc hM) '' Set.range MvPolynomial.X) ∧
      ringKrullDim (localizationAtPw_of_isStdRg hS (CodimOne.CurvesInputs.chartVariablesAlgebra S c M) (CodimOne.CurvesInputs.chartVariablesAlgebra_le_Oc_of_isStdRg hS h7 hc hM)) = (Nat.card (CodimOne.CurvesInputs.ChartVariableIndex S) : WithBot ℕ∞) := by
  letI := (CodimOne.CurvesInputs.chartVariablesAevalToClW hS h7 hc hM).toAlgebra
  haveI hL := CodimOne.CurvesInputs.isLocalization_atPrime_ker_constantCoeff_ClW_of_isStdRg hS hL1 h7 hReg hc hM
  set q := RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (CodimOne.CurvesInputs.ChartVariableIndex S) (CodimOne.CurvesInputs.liftedRationalFunctionField S) →+* CodimOne.CurvesInputs.liftedRationalFunctionField S) with hq
  haveI : UniqueFactorizationMonoid (MvPolynomial (CodimOne.CurvesInputs.ChartVariableIndex S) (CodimOne.CurvesInputs.liftedRationalFunctionField S)) := MvPolynomial.uniqueFactorizationMonoid _
  haveI : IsIntegrallyClosed (MvPolynomial (CodimOne.CurvesInputs.ChartVariableIndex S) (CodimOne.CurvesInputs.liftedRationalFunctionField S)) := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have hR : IsRegularLocalRing (Localization.AtPrime q) := IsRegularRing.isRegularLocalRing_localization q
  have hreg : IsRegularLocalRing (localizationAtPw_of_isStdRg hS (CodimOne.CurvesInputs.chartVariablesAlgebra S c M) (CodimOne.CurvesInputs.chartVariablesAlgebra_le_Oc_of_isStdRg hS h7 hc hM)) :=
    IsRegularLocalRing.of_ringEquiv
      (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (localizationAtPw_of_isStdRg hS (CodimOne.CurvesInputs.chartVariablesAlgebra S c M) _)).toRingEquiv
  refine ⟨hreg, ?_, ?_, ?_⟩
  · exact isIntegrallyClosed_of_isLocalization (localizationAtPw_of_isStdRg hS (CodimOne.CurvesInputs.chartVariablesAlgebra S c M) _) q.primeCompl q.primeCompl_le_nonZeroDivisors
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q, hq, ker_constantCoeff_eq_span_X, Ideal.map_span]
    rfl
  · exact ringKrullDim_localization_ker_constantCoeff (CodimOne.CurvesInputs.liftedRationalFunctionField S) (CodimOne.CurvesInputs.ChartVariableIndex S) _

end Loc

theorem _root_.Foliation.CodimOne.CurvesInputs.chartPolynomialLocalization_eq_ClW_chartVariablesAlgebra_of_isStdRg (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : S.chartPolynomialLocalization c M = localizationAtPw_of_isStdRg hS (CodimOne.CurvesInputs.chartVariablesAlgebra S c M) (CodimOne.CurvesInputs.chartVariablesAlgebra_le_Oc_of_isStdRg hS h7 hc hM) := by
  rw [CodimOne.CurvesInputs.chartPolynomialLocalization_eq_localizationAt_chartPolynomialBase, ← CodimOne.CurvesInputs.chartVariablesAlgebra_eq_chartPolynomialBase_of_isStdRg hS c M]
  apply le_antisymm
  · exact Algebra.adjoin_le (fun z hz => hz)
  · intro z hz; exact Algebra.subset_adjoin hz

theorem _root_.Foliation.CodimOne.CurvesInputs.natCard_chartVariableIndex (S : StrictHenselianSetting k Ω E) : Nat.card (CodimOne.CurvesInputs.ChartVariableIndex S) = S.frame.valueRank + Fintype.card S.extendedTower.Index + S.dim := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  ring

theorem _root_.Foliation.CodimOne.CurvesInputs.chartPolynomialLocalization_isRegularLocalDomain_of_isStdRg (hS : S.IsStandardRings) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u})
    {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    IsDomain (S.chartPolynomialLocalization c M) ∧ IsIntegrallyClosed (S.chartPolynomialLocalization c M) ∧
      ∃ _ : IsRegularLocalRing (S.chartPolynomialLocalization c M),
        Ideal.span {a : S.chartPolynomialLocalization c M | (∃ i, (a : E) = S.chartMonomialCoord c i) ∨ (∃ p, (a : E) = S.residueEvalInv (c.normalizedCoord p)) ∨
          ∃ i, (a : E) = S.scaledParam M i} = IsLocalRing.maximalIdeal (S.chartPolynomialLocalization c M) ∧
        ringKrullDim (S.chartPolynomialLocalization c M) = ((S.frame.valueRank + Fintype.card S.extendedTower.Index + S.dim : ℕ) : WithBot ℕ∞) := by
  obtain ⟨hreg, hic, hmax, hdim⟩ := CodimOne.CurvesInputs.isRegularLocalRing_isIntegrallyClosed_ClW_of_isStdRg hS hL1 h7 hReg hc hM
  let e : S.chartPolynomialLocalization c M ≃ₐ[k] localizationAtPw_of_isStdRg hS (CodimOne.CurvesInputs.chartVariablesAlgebra S c M) (CodimOne.CurvesInputs.chartVariablesAlgebra_le_Oc_of_isStdRg hS h7 hc hM) :=
    Subalgebra.equivOfEq _ _ (CodimOne.CurvesInputs.chartPolynomialLocalization_eq_ClW_chartVariablesAlgebra_of_isStdRg hS h7 hc hM)
  haveI hregP : IsRegularLocalRing (S.chartPolynomialLocalization c M) := IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv
  refine ⟨inferInstance, IsIntegrallyClosed.of_equiv e.symm.toRingEquiv, hregP, ?_, ?_⟩
  · have h1 : IsLocalRing.maximalIdeal (S.chartPolynomialLocalization c M) =
        (IsLocalRing.maximalIdeal (localizationAtPw_of_isStdRg hS (CodimOne.CurvesInputs.chartVariablesAlgebra S c M) (CodimOne.CurvesInputs.chartVariablesAlgebra_le_Oc_of_isStdRg hS h7 hc hM))).map e.symm.toRingEquiv :=
      (IsLocalRing.map_ringEquiv_maximalIdeal e.symm.toRingEquiv).symm
    rw [h1, hmax, Ideal.map_span]
    congr 1
    ext a
    constructor
    · rintro (⟨i, hi⟩ | ⟨p, hp⟩ | ⟨i, hi⟩)
      · refine ⟨CodimOne.CurvesInputs.chartVariablesAevalToClW hS h7 hc hM (MvPolynomial.X (.inl i)), ⟨_, ⟨_, rfl⟩, rfl⟩, Subtype.ext ?_⟩
        show CodimOne.CurvesInputs.chartVariablesAeval S c M (MvPolynomial.X (.inl i)) = (a : E)
        rw [CodimOne.CurvesInputs.chartVariablesAeval, MvPolynomial.aeval_X, hi]; rfl
      · refine ⟨CodimOne.CurvesInputs.chartVariablesAevalToClW hS h7 hc hM (MvPolynomial.X (.inr (.inl p))), ⟨_, ⟨_, rfl⟩, rfl⟩, Subtype.ext ?_⟩
        show CodimOne.CurvesInputs.chartVariablesAeval S c M (MvPolynomial.X (.inr (.inl p))) = (a : E)
        rw [CodimOne.CurvesInputs.chartVariablesAeval, MvPolynomial.aeval_X, hp]; rfl
      · refine ⟨CodimOne.CurvesInputs.chartVariablesAevalToClW hS h7 hc hM (MvPolynomial.X (.inr (.inr i))), ⟨_, ⟨_, rfl⟩, rfl⟩, Subtype.ext ?_⟩
        show CodimOne.CurvesInputs.chartVariablesAeval S c M (MvPolynomial.X (.inr (.inr i))) = (a : E)
        rw [CodimOne.CurvesInputs.chartVariablesAeval, MvPolynomial.aeval_X, hi]; rfl
    · rintro ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩
      have hv : ((e.symm.toRingEquiv (CodimOne.CurvesInputs.chartVariablesAevalToClW hS h7 hc hM (MvPolynomial.X v)) : S.chartPolynomialLocalization c M) : E) = CodimOne.CurvesInputs.chartVariables S c M v := by
        show CodimOne.CurvesInputs.chartVariablesAeval S c M (MvPolynomial.X v) = _
        rw [CodimOne.CurvesInputs.chartVariablesAeval, MvPolynomial.aeval_X]
      rcases v with i | p | i
      · exact Or.inl ⟨i, hv⟩
      · exact Or.inr (Or.inl ⟨p, hv⟩)
      · exact Or.inr (Or.inr ⟨i, hv⟩)
  · rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv, hdim, CodimOne.CurvesInputs.natCard_chartVariableIndex]

end Foliation.Curves.LocalToGlobal
