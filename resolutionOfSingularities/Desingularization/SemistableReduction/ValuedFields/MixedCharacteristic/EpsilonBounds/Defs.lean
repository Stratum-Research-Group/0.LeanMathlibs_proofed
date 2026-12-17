import Desingularization.SemistableReduction.ValuedFields.Charts.Basic
import Desingularization.SemistableReduction.ValuedFields.Charts.StandardChartDefs
import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.ReductionPrinciples
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdaptedBases
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.EpsilonInvariant

open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

def IsLogEtale (C C' : MonomialChart w K) : Prop := C.R ≤ C'.R ∧ ∀ i, C'.monomial (C.x i)

def parameterInField (C : MonomialChart w K) (i : C.Index) : K := ⟨C.parameter i, C.mem_field (C.t_mem i)⟩

noncomputable def jacobianMatrix (C C' : MonomialChart w K) (d' : C'.Index → Derivation k K Ω) : Matrix C.Index C'.Index Ω :=
  Matrix.of fun i j => d' j (parameterInField C i) / C.valuation i

variable (k Ω w)

def HasUniqueJacobian : Prop :=
  ∀ (K : IntermediateField k Ω) (C C' : MonomialChart w K), (∃ J, C.IsLogJacobian C' J) ∧
    ∀ J₁ J₂, C.IsLogJacobian C' J₁ → C.IsLogJacobian C' J₂ → w J₁ = w J₂

def IsJacobianIntegral : Prop :=
  ∀ (K : IntermediateField k Ω) (C C' : MonomialChart w K) (J : Ω), IsLogEtale C C' → C.IsLogJacobian C' J → J ∈ C'.R ∧ J ≠ 0

def IsJacobianMultiplicative : Prop :=
  ∀ (K : IntermediateField k Ω) (C C' C'' : MonomialChart w K) (J J' J'' : Ω), C.IsLogJacobian C' J → C'.IsLogJacobian C'' J' →
    C.IsLogJacobian C'' J'' → w J'' = w J * w J'

def HasBoundedJacobian : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K) (d : C.Index → Derivation k K Ω) (M : ℝ≥0), C.IsDual d →
    (∀ i (f : K), w (d i f) ≤ M * w (f : Ω)) → ∀ (C' : MonomialChart w K) (J : Ω), C.IsLogJacobian C' J →
      1 ≤ M ^ (C.r + C.c + C.s) * w J

def IsEpsilonFinite : Prop :=
  ∀ K : IntermediateField k Ω, AdditiveCurves.IsBroad k (restrict w K) → ∀ C : MonomialChart w K, 0 < C.expNegEpsilon

def IsEpsilonAdditive : Prop :=
  ∀ K : IntermediateField k Ω, LocalUniformizationAbove w K → ∀ (C C' : MonomialChart w K) (J : Ω), C.Dominates C' → C.IsLogJacobian C' J →
    C.expNegEpsilon = w J * C'.expNegEpsilon

def HasEpsilonInfimum : Prop :=
  ∀ K : IntermediateField k Ω, LocalUniformizationAbove w K → AdditiveCurves.IsBroad k (restrict w K) → ∀ (C : MonomialChart w K) (δ : ℝ≥0), δ < 1 →
    ∃ C' : MonomialChart w K, C.Dominates C' ∧ δ < C'.expNegEpsilon

def IsEpsilonSmall : Prop :=
  ∀ K : IntermediateField k Ω, IsValuedFunctionFieldOverGround k (restrict w K) → AdditiveCurves.IsBroad k (restrict w K) →
    ∀ A, IsAffine w K A → ∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0) → ∀ δ : ℝ≥0, δ < 1 →
      ∃ C : MonomialChart w K, C.HasDenominatorsOver A ∧ (∀ ψ ∈ Ψ, C.HasCenterOn ψ) ∧ δ < C.expNegEpsilon ∧ δ < w (algebraMap k Ω C.π)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.EpsilonInvariant
