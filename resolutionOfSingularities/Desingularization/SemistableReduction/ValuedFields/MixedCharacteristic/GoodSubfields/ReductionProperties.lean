import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.AlgClosedCountableValuedReduction
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.Tilt.MixedCharValuedField
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.NewtonLifting.Defs
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdaptedBases
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.Defs
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.GoodBasis
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def IsBroad (K : IntermediateField k Ω) : Prop := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBroad k (restrict w K)

def valuationRing (K : IntermediateField k Ω) : Subalgebra (Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w) Ω where
  carrier := {f | f ∈ K ∧ w f ≤ 1}
  mul_mem' := fun ha hb => ⟨K.mul_mem ha.1 hb.1, by rw [map_mul]; exact mul_le_one' ha.2 hb.2⟩
  add_mem' := fun ha hb => ⟨K.add_mem ha.1 hb.1, (w.map_add _ _).trans (max_le ha.2 hb.2)⟩
  algebraMap_mem' := fun c => ⟨K.algebraMap_mem c.1, c.2⟩

variable {w} in
def toField {K : IntermediateField k Ω} (f : valuationRing w K) : K := ⟨f.1, f.2.1⟩

variable {w} in
def toValuationRing {K : IntermediateField k Ω} (f : valuationRing w K) : (restrict w K).integer := ⟨toField f, f.2.2⟩

def IsLiftable (K : IntermediateField k Ω) {n : ℕ} (τ : Fin n → valuationRing w K) (ϖ : LocalUniformization.valuationRing k w) : Prop :=
  letI := FormalSmoothness.integralAlgebra (w.comap (algebraMap k Ω)) (restrict w K) (fun _ => rfl)
  Subsingleton (Algebra.H1Cotangent (Algebra.adjoin (LocalUniformization.valuationRing k w) (Set.range fun i => toValuationRing (τ i))) (restrict w K).integer) ∧
    ∀ x : KaehlerDifferential (Algebra.adjoin (LocalUniformization.valuationRing k w) (Set.range fun i => toValuationRing (τ i))) (restrict w K).integer,
      algebraMap (LocalUniformization.valuationRing k w) (restrict w K).integer ϖ • x = 0

def IsGoodBasis (E : ℝ≥0) (K : IntermediateField k Ω) {n : ℕ} (τ : Fin n → valuationRing w K) : Prop :=
  IsTranscendenceBasis k (fun i => toField (τ i)) ∧ (∀ i, 1 ≤ E * w (τ i : Ω)) ∧
    ∃ d : Fin n → Derivation k K K, (∀ i j, d i (toField (τ j)) = if i = j then toField (τ j) else 0) ∧
      ∀ i (g : K), w (d i g : Ω) ≤ E * w (g : Ω)

def baseConstant (p n : ℕ) : ℕ := 4 * p + n * (p - 1)
def goodBasisConstant (p n : ℕ) : ℕ := baseConstant p n + n * (p - 1) + 1

def IsSmall (p n : ℕ) (E : ℝ≥0) : Prop := 1 < E ∧ (E ^ goodBasisConstant p n) ^ 2 * w (p : Ω) < 1

def transferOutcome (K : IntermediateField k Ω) : Prop :=
  ∃ (K' : IntermediateField k Ω) (_ : LocalUniformization.MonomialChart w K'), IsValuedFunctionFieldOverGround k (restrict w K') ∧ henselization w K' = henselization w K ∧
    Algebra.trdeg k K' = Algebra.trdeg k K ∧ LocalUniformization.HasSameRationalRankAndResidueTranscendenceDegree w K' K

end

section
variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def IsNarrow : Prop :=
  ∀ K : IntermediateField k Ω, IsValuedFunctionFieldOverGround k (restrict w K) → ¬ IsBroad w K → LocalUniformization.HasPositiveCorank w K ∧ ∃ l T, IsTerminal w K l T

def HasTransfer : Prop := ∀ K : IntermediateField k Ω, IsValuedFunctionFieldOverGround k (restrict w K) → IsBroad w K → transferOutcome w K

def HasDescent : Prop :=
  ∀ (K : IntermediateField k Ω) (C : LocalUniformization.MonomialChart w K), IsValuedFunctionFieldOverGround k (restrict w K) → 0 < C.c → ∃ l T, IsTerminal w K l T

def HasInitialReduction : Prop :=
  ∀ (K : IntermediateField k Ω) (C : LocalUniformization.MonomialChart w K), IsValuedFunctionFieldOverGround k (restrict w K) → C.c = 0 → LocalUniformization.LocalUniformizationAbove w K

def HasNearSupremum : Prop :=
  ∀ K : IntermediateField k Ω, IsValuedFunctionFieldOverGround k (restrict w K) → IsBroad w K → ∀ n : ℕ, Algebra.trdeg k K = n → ∀ E : ℝ≥0, 1 < E →
    ∃ τ : Fin n → valuationRing w K, IsGoodBasis w E K τ

end
end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications
