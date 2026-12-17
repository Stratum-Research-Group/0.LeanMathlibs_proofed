import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.FieldDerivation
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.BoundedDualOperator
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]
variable {L : IntermediateField k Ω} {n : ℕ} {τb : Fin n → tiltIntegers p w} {E : ℝ≥0} {Es : ℕ → ℝ≥0}
  {d : ∀ N, Fin n → Derivation k (level L τb N) (level L τb N)} {γ π : tiltIntegers p w}

noncomputable def valuationLattice (L : IntermediateField k Ω) {n : ℕ} (τb : Fin n → tiltIntegers p w) : Valuation (lattice L τb) ℝ≥0 :=
  (tiltFieldValuation p w).comap (algebraMap (lattice L τb) (tiltMaximalIdeal p w))

theorem latticeValuation_apply (x : lattice L τb) : valuationLattice L τb x = tiltFieldValuation p w (x : tiltMaximalIdeal p w) := rfl

instance instCharPLattice : CharP (lattice L τb) p :=
  (algebraMap (lattice L τb) (tiltMaximalIdeal p w)).charP (algebraMap (lattice L τb) (tiltMaximalIdeal p w)).injective p

theorem Tower.generator_mem (T : Tower L τb E Es d) (j : Fin n) : τb j ∈ valuationBound L τb :=
  fun N => ⟨tauPow τb N j, T.generatorAt_mem N j, by simp [tauPow]⟩

theorem Tower.generator_ne_zero (T : Tower L τb E Es d) (j : Fin n) : τb j ≠ 0 := fun h => by
  have := (T.frame 0).ge j
  rw [tauPow, h, root_apply_zero] at this
  simp at this

namespace DerivationData
variable (H : DerivationData L τb E Es d γ π)
include H

noncomputable def linearTerm (j : Fin n) : lattice L τb := ⟨inclusionMap p w (τb j), inclusion_mem_lattice (H.T.generator_mem j)⟩

theorem derivation_generator (i j : Fin n) : H.derivation i (H.linearTerm j) = (if i = j then 1 else 0) * H.linearTerm j := by
  apply Subtype.ext
  rw [derivation_apply]
  have := H.fieldDerivation_generator i j
  simp only [linearTerm]
  rw [this]
  split_ifs <;> simp

theorem logDeriv : BoundedDualData (valuationLattice L τb) H.derivation H.linearTerm E where
  one_le := H.T.E0 ▸ H.T.one_le_ramificationIndex 0
  dual := H.derivation_generator
  bound i x := H.fieldDerivation_norm_le i x.2
  ne j h := inclusion_ne_zero (H.T.generator_ne_zero j) (congrArg Subtype.val h)

theorem coe_monomial {q : ℕ} (a : Fin n → Fin q) : ((monomial H.linearTerm a : lattice L τb) : tiltMaximalIdeal p w) = monomialBound τb 0 a := by
  simp [monomial, monomialBound, linearTerm, map_prod, map_pow]

theorem linearIndependent (c : (Fin n → Fin p) → tiltMaximalIdeal p w) (hc : ∀ a, c a ∈ lattice L τb) (h : ∑ a, c a ^ p * monomialBound τb 0 a = 0) :
    c = 0 := by
  have := H.logDeriv.linearIndependent p (fun a => ⟨c a, hc a⟩) (Subtype.ext (by
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_pow, H.coe_monomial]
    exact h))
  funext a
  exact congrArg Subtype.val (congrFun this a)

end DerivationData

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower
