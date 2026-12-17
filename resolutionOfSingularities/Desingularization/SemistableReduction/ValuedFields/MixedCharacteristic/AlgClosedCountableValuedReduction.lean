import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.AmbientExtension.ValuedFieldExtension
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic

def SemistableReductionMixedCharOfAlgClosedCountableValued (X : ∀ (_ : ℕ) (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω], Valuation Ω ℝ≥0 → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharZero k] (Ω : Type u) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), PositiveCharacteristic.IsCompleteValuation w → Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)) → w (p : Ω) < 1 → X p k Ω w

theorem hasLocalUniformizationMonomialDenominators_of_mixedChar {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0) (hv : IsValuedFunctionFieldOverGround k v) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (w : Valuation Ω ℝ≥0)
      (F : IntermediateField k Ω), PositiveCharacteristic.IsCompleteValuation w ∧ IsValuedFunctionFieldOverGround k (restrict w F) ∧ Algebra.trdeg k F = Algebra.trdeg k K ∧
      (∀ c : k, w (algebraMap k Ω c) = v (algebraMap k K c)) ∧
      (Desingularization.SemistableReduction.PositiveCharUniformization.HasLocalUniformizationMonomialDenominators (w.comap (algebraMap k Ω)) (restrict w F) → Desingularization.SemistableReduction.PositiveCharUniformization.HasLocalUniformizationMonomialDenominators (v.comap (algebraMap k K)) v) := by
  obtain ⟨Ω, _, _, w, ι, hw, hι⟩ := AmbientExtension.exists_extension v hv.2.2
  let _ : Algebra k Ω := (ι.comp (algebraMap k K)).toAlgebra
  let ιa : K →ₐ[k] Ω := { ι with commutes' := fun c => rfl }
  let e := ιa.equivFieldRange
  have he : ∀ x, restrict w ιa.fieldRange (e x) = v x := fun x => hι x
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, w, ιa.fieldRange, hw,
    ValuedFieldExtensions.AmbientCompletion.isFunctionField_map e he hv, e.trdeg_eq.symm, fun c => hι (algebraMap k K c), fun h => ?_⟩
  have hc : w.comap (algebraMap k Ω) = v.comap (algebraMap k K) :=
    Valuation.ext fun c => hι (algebraMap k K c)
  rw [hc] at h
  exact Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarInequality.Transport.hasLocalUniformizationMonomialDenominators_map e.symm (ValuedFieldExtensions.AmbientCompletion.symm e he) h

theorem localUniformizationMonomialDenominatorsMixedChar_of_localUniformization
    (hMS : SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun _ k _ Ω _ _ w => LocalUniformization.SemistableModelExists k Ω w)
    (hABH : SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun _ k _ Ω _ _ w => LocalUniformization.AbhyankarInequality k Ω w)
    (hTP : SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun _ k _ Ω _ _ w => ∀ n, LocalUniformization.TowerLocalUniformization k Ω w n) : Desingularization.SemistableReduction.ValuedFunctionFields.LocalUniformizationMonomialDenominatorsMixedChar.{u} := by
  intro p _ C _ _ vC hC hp L _ _ v hv
  have e : v.comap (algebraMap C L) = vC := Valuation.ext hv.2
  obtain ⟨n, hn⟩ := LocalUniformization.localUniformization_compose_finite C L hv.1
  obtain ⟨t, h0, h1⟩ := hC.2.1
  have hV : IsValuedFunctionFieldOverGround C v :=
    ⟨hv.1, e ▸ hC, algebraMap C L t, by rw [hv.2]; exact h0, by rw [hv.2]; exact h1⟩
  obtain ⟨Ω, _, _, _, w, F, hw, hF, ht, hc, hback⟩ := hasLocalUniformizationMonomialDenominators_of_mixedChar L v hV
  have hpΩ : w (p : Ω) < 1 := by
    have h := hc (p : C)
    rw [hv.2, map_natCast (algebraMap C Ω)] at h
    rw [h]
    exact hp
  have hLocalUniformization := LocalUniformization.localUniformization_of_compose (hMS p C Ω w hw hF.2.1 hpΩ) (hABH p C Ω w hw hF.2.1 hpΩ) n
    (hTP p C Ω w hw hF.2.1 hpΩ n) F hF (ht.trans_le hn)
  exact e ▸ hback (ValuationCharts.localUniformizationTransfer C Ω w F hF hLocalUniformization)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic
