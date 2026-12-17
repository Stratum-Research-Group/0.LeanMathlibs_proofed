import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.MonomialChart
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.DualMonomialChart
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

namespace Duality
variable {K : IntermediateField k Ω} (C : LocalUniformization.MonomialChart w K)

def distinguishedCoordDeriv : C.Index → Ω := Sum.elim (fun _ => -C.x0) (fun _ => 0)

noncomputable def base : Subalgebra (valuationRing k w) Ω := Algebra.adjoin (valuationRing k w) (insert C.x0 (Set.range C.parameter))

def IsDual (θ : Ω) (G : Polynomial Ω) : Prop :=
  G.Monic ∧ (∀ n, G.coeff n ∈ Duality.base C) ∧ G.eval θ = 0 ∧ w ((derivative G).eval θ) = 1 ∧
    (C.R : Set Ω) = valuationCenter w (Algebra.adjoin (valuationRing k w) (insert θ (insert C.x0 (Set.range C.parameter))))

end Duality

variable (k Ω w)

def DualMonomialChartConditions : Prop :=
  ∀ (K : IntermediateField k Ω) (C : LocalUniformization.MonomialChart w K), (∃ d, C.IsDual d) ∧
    ∀ d, C.IsDual d → (∀ i (f : K), (f : Ω) ∈ C.R → d i f ∈ C.R) ∧
      (∀ i (f : K), (f : Ω) = C.x0 → d i f = Duality.distinguishedCoordDeriv C i) ∧ (∀ i (f : K), d i f ∈ K) ∧
      (∀ d', C.IsDual d' → d' = d) ∧
      ∀ (D : Derivation k K Ω) (τ : C.Index → K), (∀ i, (τ i : Ω) = C.parameter i) →
        ∀ f, D f = ∑ i, D (τ i) / C.valuation i * d i f

def DualMonomialChart : Prop :=
  ∀ (K : IntermediateField k Ω) (C : LocalUniformization.MonomialChart w K) (θ : Ω) (G : Polynomial Ω), Duality.IsDual C θ G →
    ∀ d, C.IsDual d → (∀ i (f : K), (f : Ω) ∈ C.R → d i f ∈ C.R) ∧
      (∀ i (f : K), (f : Ω) = C.x0 → d i f = Duality.distinguishedCoordDeriv C i)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.DualMonomialChart
