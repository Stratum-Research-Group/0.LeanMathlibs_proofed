import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.Retractions.Descent
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.CountableValuedDensity.ValuationIndependentMorphism
open IntermediateField KaehlerDifferential
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Retraction
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem expand_eq {O : Type*} [CommRing O] [Algebra O k] {vC : Valuation k ℝ≥0} (hO : vC.Integers O)
    (l : IntermediateField k Ω) [Algebra O l] [IsScalarTower O k l] {ι : Type*} [Fintype ι] (τ c : ι → l) (a : l)
    (hexp : ∀ D : Derivation k l Ω, D a = ∑ i, D (τ i) * (c i : Ω)) :
    D O l a = ∑ i, c i • D O l (τ i) := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff l]
  intro φ
  let δ : Derivation k l l := TaylorAlgebra.derivationToField (TaylorAlgebra.exists_eq_div_of_integers hO) (φ.compDer (D O l))
  have hδ : ∀ x, δ x = φ (D O l x) := fun x => rfl
  let δ' : Derivation k l Ω := (Algebra.linearMap l Ω).compDer δ
  have hδ' : ∀ x, δ' x = ((δ x : l) : Ω) := fun x => rfl
  have h := hexp δ'
  simp only [hδ', hδ] at h
  rw [map_sub, map_sum, sub_eq_zero]
  apply Subtype.ext
  rw [h]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.map_smul, smul_eq_mul, mul_comm]
  rfl

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Retraction
