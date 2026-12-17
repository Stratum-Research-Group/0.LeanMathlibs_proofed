import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.MonomialSpanSeparability.GeneratorSubfield
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.PowCharLinearIndependence
open IntermediateField

universe u

namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning

open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning.GeneratorSpan

theorem exists_pBasis : polynomialBasis := by
  intro p C K _ _ _ n t hS f
  have hp : p.Prime := hS.1
  haveI := Fact.mk hp
  haveI : CharP C p := hS.2.1
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap C K).injective p
  haveI : Algebra.IsSeparable (adjoin C (Set.range t)) K := hS.2.2.2.2.2
  obtain ⟨a, ha⟩ := span_monomials_eq_top p C K n t hS f
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨T, hT0, hT1⟩ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PowerSeriesBounds.exists_variable t hS.2.2.2.1
    (fun g => Algebra.IsSeparable.isSeparable _ g)
  have hz : ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial t I * (b - a) I ^ p = 0 := by
    have e : ∀ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial t I * (b - a) I ^ p =
        monomial p n t I * b I ^ p - monomial p n t I * a I ^ p := fun I => by
      rw [Pi.sub_apply, sub_pow_char, mul_sub]; rfl
    simp only [e, Finset.sum_sub_distrib]
    unfold IsRepresentative at ha hb
    rw [← ha, ← hb, sub_self]
  have := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PowerSeriesBounds.linearIndependent_pow_char (p := p) t T hT0 hT1 (b - a) hz
  exact sub_eq_zero.mp this

theorem exists_ringHom : ExistsComparisonMap := by
  intro p C K _ _ _ n t hS
  classical
  have hu := exists_pBasis p C K n t hS
  refine ⟨fun f => (hu f).choose (fun _ => ⟨0, hS.1.pos⟩), fun f a ha => ?_⟩
  have := (hu f).unique (hu f).choose_spec.1 ha
  simp only [this]

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning
