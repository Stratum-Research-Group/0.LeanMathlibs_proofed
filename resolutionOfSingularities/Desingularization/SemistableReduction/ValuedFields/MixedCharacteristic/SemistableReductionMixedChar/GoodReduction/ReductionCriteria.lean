import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.ResidueExtensionValuationSubring
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TaylorDerivations.DerivationVanishingOnTowers
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionData.InductiveBound
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.Defs
open IntermediateField KaehlerDifferential
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.GoodReduction
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications

theorem semistableReductionMixedCharForAll_of_goodStrictHenselization : SemistableReductionMixedCharForAll.{u} → UniversalGoodStrictHenselization.{u} := fun hSemistableReductionMixedChar p hp' k _ _ Ω _ _ _ w hc hG hp K _ τ E _ hB =>
  have hF : GoodBasis.ExistsGlobalSectionLift w K τ E :=
    TaylorAlgebra.derivations_vanish_all hG hB (hSemistableReductionMixedChar p k Ω w hc hG hp K).1 (hSemistableReductionMixedChar p k Ω w hc hG hp K).2.1
  ⟨hF, TaylorAlgebra.derivations_vanish hp'.out.pos hB hF⟩

theorem semistableReductionMixedCharForAll_of_hasReduction : HasPreparation.{u} → HasReduction.{u} := fun hA p _ k _ _ Ω _ _ _ w _ hG K n H LL Lf Cf hS e τ₂ hτ₂ =>
  ValuationTransfer.inductive_bound hA p k Ω w hG K n H LL Lf Cf hS e τ₂ hτ₂

theorem semistableReductionMixedCharForAll_of_goodResidueExtension : SemistableReductionMixedCharForAll.{u} → UniversalGoodResidueExtension.{u} := by
  intro hSemistableReductionMixedChar p _ k _ _ Ω _ _ _ w hc hG hp K n τ E d hB π a hpπ hπ1 ha hda
  obtain ⟨hTf, -, hApproxByUniformizer⟩ := hSemistableReductionMixedChar p k Ω w hc hG hp K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  let _ := FormalSmoothness.integralAlgebra (w.comap (algebraMap k Ω)) (restrict w K) (fun _ => rfl)
  have : IsScalarTower (w.comap (algebraMap k Ω)).integer (restrict w K).integer K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hG' : TaylorAlgebra.AdmissibleAlgebraData (restrict w K) (fun i => (⟨τ i, hB.mem i⟩ : K)) E d :=
    ⟨hB.one_le, AlgebraicIndependent.of_comp K.val (x := fun i => (⟨τ i, hB.mem i⟩ : K)) hB.indep,
      fun h => (Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.isAlgebraic_iff (fun i => (⟨τ i, hB.mem i⟩ : K)) h).2 (hB.alg h h.2), hB.le_one, hB.ge,
      fun i j => Subtype.ext (by rw [hB.dual i j _ rfl]; split_ifs <;> rfl), hB.bound⟩
  have hp0 : w (p : Ω) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hπ0 : w (algebraMap k Ω π) ≠ 0 := fun h => hp0 (le_antisymm (h ▸ hpπ) zero_le)
  obtain ⟨ω, hω⟩ := mem_valuationSubring (O := (w.comap (algebraMap k Ω)).integer) (V := (restrict w K).integer) hG'
    (Valuation.integer.integers _) (Valuation.integer.integers _) (fun _ => rfl)
    (fun i => ⟨⟨τ i, hB.mem i⟩, hB.le_one i⟩) (fun _ => rfl) hTf ⟨π, hπ1.le⟩ hπ0 ⟨a, ha⟩ hda
  obtain ⟨h, b, hb⟩ := hApproxByUniformizer ⟨π, hπ1.le⟩ (by rw [Valuation.comap_apply, map_natCast]; exact hpπ) hπ1 ⟨a, ha⟩
    ⟨ω, by rw [hω, algebraMap_smul]⟩
  refine ⟨h, ?_⟩
  have h4 : (a : Ω) - ((h : K) : Ω) ^ p = algebraMap k Ω π * ((b : K) : Ω) :=
    congrArg (fun z : (restrict w K).integer => ((z : K) : Ω)) hb
  rw [h4, map_mul]
  exact mul_le_of_le_one_right' b.2

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.GoodReduction
