import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GaussNormBounds.Unramified
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GaussNormBounds.GaussNorm
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.MonomialSpanSeparability.SeparableSpan
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.MonomialSpanSeparability.PBasis
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationSetting
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.SemistableNormalForm
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.SemistableReductionSetting
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselLifting.HenselLift
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.OrthogonalReduction
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselLifting.ResidueRootLift
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.MonomialCharts.ChartOrderReduction
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.HenselizationComparison.HenselizationLink
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.AbhyankarCriteria
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselianCriteria.HenselianValuationRing
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselianCriteria.FiniteResidueField
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselianCriteria.IntegralResidueLift
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselianCriteria.HenselianCriterion
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.ValueIndependence
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.AbhyankarValuation
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.TorsionValueGroup
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.GaussValuationFractionField
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.FiniteOver
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.MvPolynomialGaussValuation
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.ResidueFromValueIndependence
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.SeparableResidueGenerator
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.PerfectResidueField
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.ResidueLift
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.ResidueFieldFiniteType
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.ResidueFieldCompatibility
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.RegularCompatibility
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.HenselianField
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.HenselizationMembership
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarInequality.AbhyankarInequality
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.AlgebraicHenselian
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.ValuationBasis
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.GaussValuationCharacterization
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.GaussValuation.GaussValuation
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.GaussValuation.GaussValuationProperty
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.HenselianCriteria.HenselianCriteria
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselianCriteria.LiftingContext
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselianCriteria.ResidueDerivative
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ShapeInvariance
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ThinThickDichotomy Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s : ℕ}
  {x : Fin r → Ω} {W : Fin s → Ω}

theorem lift_eq (Q : MvPolynomial (Fin s) C) (h : ∀ d, w ((Q.coeff d : C) : Ω) ≤ 1) :
    ∃ q : MvPolynomial (Fin s) (valuationRing C w), MvPolynomial.map (valuationRing C w).subtype q = Q := by
  refine ⟨∑ d ∈ Q.support, MvPolynomial.monomial d (⟨Q.coeff d, h d⟩ : valuationRing C w), ?_⟩
  rw [map_sum]
  simp only [MvPolynomial.map_monomial, Subring.subtype_apply]
  exact Q.support_sum_monomial_coeff

theorem eq_of_isAlgClosedNontrivialCountableValued (θ : Ω) : grothendieckGroup C x W θ = InitialDivisor C x W ⊔ (↥C)⟮θ⟯ := by
  rw [grothendieckGroup, InitialDivisor, adjoin_union]

noncomputable def shapeEvaluation (w : Valuation Ω ℝ≥0) (C : Subfield Ω) (W : Fin s → Ω) :
    MvPolynomial (Fin s) (valuationRing C w) →+* Ω := (evalWeight C W).comp (MvPolynomial.map (valuationRing C w).subtype)

theorem isShape_of_isAlgClosedNontrivialCountableValued {p : ℕ} (hp : p.Prime) (hS : MixedCharacteristic.HenselianCase.LocalReduction.SemistableReductionSetting p w C) (hpre : modelShape w C x W) {θ : Ω}
    (hθ : w θ ≤ 1) (P : Polynomial (MvPolynomial (Fin s) C))
    (hPc : ∀ n d, w (((P.coeff n).coeff d : C) : Ω) ≤ 1) (hlc : w (evalWeight C W P.leadingCoeff) = 1)
    (h0 : (P.map (evalWeight C W)).eval θ = 0) (h1 : w ((P.map (evalWeight C W)).derivative.eval θ) = 1) :
    IsSemistableShape w C x W θ := by
  classical
  have : IsAlgClosed Ω := hS.2.1
  have : CharZero Ω := hS.1.1
  have : CharZero C := ((algebraMap C Ω).charZero_iff (algebraMap C Ω).injective).2 inferInstance
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField C := InfinitePerfectField.of_perfectField C
  have hw : trivialValuation C Ω w := Or.inr hS.2.2.2
  have hB := AlgebraicallyClosedValuedField.isHenselian_iff_exists_root hw
  have hW1 : ∀ l, w (W l) ≤ 1 := fun l => (valuation_eq_valuation hpre l).le
  have hWE : ∀ l, W l ∈ InitialDivisor C x W := fun l => subset_adjoin _ _ (Or.inr ⟨l, rfl⟩)
  obtain ⟨F, hF⟩ := (hB (InitialDivisor C x W)).1
  have himm := ((hB (InitialDivisor C x W)).2.2.2 F hF).1
  have hun := isUnramified hw hF (P := P.map (evalWeight C W)) (θ := θ)
    (fun i => by rw [coeff_map]; exact AbhyankarValuation.eval_mem_of_isValueIndependent C W _ hWE _)
    (fun i => by rw [coeff_map]; exact AbhyankarValuation.eval_le w C W _ (hPc i) hW1) h0 h1 hθ
  have hpow : ∀ j : ℕ, w (θ ^ j) ≤ 1 := fun j => by rw [map_pow]; exact pow_le_one₀ zero_le hθ
  refine ⟨hpre.1, hpre.2.1, ⟨hθ, P, hPc, hlc, h0, h1⟩, ?_, ?_⟩
  · intro b hb hb0
    rw [eq_of_isAlgClosedNontrivialCountableValued] at hb
    obtain ⟨B, hbB, hBle⟩ := hun b hb
    have hwb : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb0
    obtain ⟨j, hj⟩ : ∃ j, w b ≤ w (B.coeff j : Ω) := by
      by_contra hcon
      push Not at hcon
      have hlt : w (aeval θ B) < w b := by
        rw [aeval_eq_sum_range]
        refine w.map_sum_lt hwb fun i _ => ?_
        rw [Algebra.smul_def, map_mul]
        exact (mul_le_of_le_one_right zero_le (hpow i)).trans_lt (hcon i)
      rw [← hbB] at hlt
      exact lt_irrefl _ hlt
    have hcj : w (B.coeff j : Ω) = w b := le_antisymm (hBle j) hj
    have hc0 : (B.coeff j : Ω) ≠ 0 := (Valuation.ne_zero_iff w).1 (by rw [hcj]; exact hwb)
    obtain ⟨e, he, hlt⟩ := himm _ (B.coeff j).2 hc0
    have hwe : w e = w (B.coeff j : Ω) :=
      Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap]; exact hlt)
    have he0 : e ≠ 0 := (Valuation.ne_zero_iff w).1 (by rw [hwe, hcj]; exact hwb)
    obtain ⟨γ, α, hγ, hval⟩ := MixedCharacteristic.HenselianCase.LocalReduction.GaussValuation.gaussValuation_spec p w C hp hS r s x W hpre.1 hpre.2.1 e he he0
    exact ⟨γ, α, hγ, by rw [← hcj, ← hwe, hval]⟩
  · intro u hu hu1
    rw [eq_of_isAlgClosedNontrivialCountableValued] at hu
    obtain ⟨B, huB, hBle⟩ := hun u hu
    rw [hu1] at hBle
    have hex : ∀ j, ∃ q d : MvPolynomial (Fin s) (valuationRing C w), w (shapeEvaluation w C W d) = 1 ∧
        w ((B.coeff j : Ω) - shapeEvaluation w C W q / shapeEvaluation w C W d) < 1 := fun j => by
      obtain ⟨e, he, he1, hlt⟩ : ∃ e ∈ InitialDivisor C x W, w e ≤ 1 ∧ w ((B.coeff j : Ω) - e) < 1 := by
        by_cases hc0 : (B.coeff j : Ω) = 0
        · exact ⟨0, zero_mem _, by simp, by rw [hc0]; simp⟩
        · obtain ⟨e, he, hlt⟩ := himm _ (B.coeff j).2 hc0
          have hwe : w e = w (B.coeff j : Ω) :=
            Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap]; exact hlt)
          exact ⟨e, he, by rw [hwe]; exact hBle j, hlt.trans_le (hBle j)⟩
      obtain ⟨Q, D, hQ, hD, hD1, happ⟩ := gaussNorm_eq_one_of_isAlgClosedNontrivialCountableValued hpre he he1
      obtain ⟨q, rfl⟩ := lift_eq Q hQ
      obtain ⟨d, rfl⟩ := lift_eq D hD
      refine ⟨q, d, hD1, ?_⟩
      rw [show (B.coeff j : Ω) - shapeEvaluation w C W q / shapeEvaluation w C W d =
        ((B.coeff j : Ω) - e) + (e - shapeEvaluation w C W q / shapeEvaluation w C W d) by ring]
      exact w.map_add_lt hlt happ
    choose q d hd1 happ using hex
    set I := Finset.range (B.natDegree + 1) with hI
    have hd0 : ∀ j, shapeEvaluation w C W (d j) ≠ 0 := fun j h => by
      have := hd1 j; rw [h, map_zero] at this; exact zero_ne_one this
    set Q' : Polynomial (MvPolynomial (Fin s) (valuationRing C w)) :=
      ∑ j ∈ I, Polynomial.monomial j (q j * ∏ i ∈ I.erase j, d i) with hQ'
    set D' : MvPolynomial (Fin s) (valuationRing C w) := ∏ j ∈ I, d j with hD'
    have hDev : shapeEvaluation w C W D' = ∏ j ∈ I, shapeEvaluation w C W (d j) := by rw [hD', map_prod]
    have hD'0 : shapeEvaluation w C W D' ≠ 0 := by rw [hDev]; exact Finset.prod_ne_zero_iff.2 fun j _ => hd0 j
    have hQev : ((Q'.map (MvPolynomial.map (valuationRing C w).subtype)).map (evalWeight C W)).eval θ / shapeEvaluation w C W D' =
        ∑ j ∈ I, shapeEvaluation w C W (q j) / shapeEvaluation w C W (d j) * θ ^ j := by
      rw [Polynomial.map_map, hQ', Polynomial.map_sum, eval_finsetSum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_monomial, eval_monomial, hDev, ← Finset.mul_prod_erase I _ hj]
      have e1 : ((evalWeight C W).comp (MvPolynomial.map (valuationRing C w).subtype)) (q j * ∏ i ∈ I.erase j, d i) =
          shapeEvaluation w C W (q j) * ∏ i ∈ I.erase j, shapeEvaluation w C W (d i) := by
        rw [map_mul, map_prod]; rfl
      rw [e1]
      have h2 : ∏ i ∈ I.erase j, shapeEvaluation w C W (d i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hd0 i
      field_simp [hd0 j]
    refine ⟨Q'.map (MvPolynomial.map (valuationRing C w).subtype), MvPolynomial.map (valuationRing C w).subtype D', fun n e => ?_,
      fun e => ?_, ?_, ?_⟩
    · rw [Polynomial.coeff_map, MvPolynomial.coeff_map]; exact ((Q'.coeff n).coeff e).2
    · rw [MvPolynomial.coeff_map]; exact (D'.coeff e).2
    · show w (shapeEvaluation w C W D') = 1
      rw [hDev, map_prod]; exact Finset.prod_eq_one fun j _ => hd1 j
    · show w (u - _ / shapeEvaluation w C W D') < 1
      rw [hQev, huB, aeval_eq_sum_range, ← Finset.sum_sub_distrib]
      refine w.map_sum_lt one_ne_zero fun j _ => ?_
      rw [Algebra.smul_def, ← sub_mul, map_mul]
      exact (mul_le_of_le_one_right zero_le (hpow j)).trans_lt (happ j)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ShapeInvariance
