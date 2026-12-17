import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.Henselization.HenselizationOverGround
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

noncomputable def localHenselization {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [Algebra k Ω] (κ : Subfield Ω) (w : Valuation Ω ℝ≥0)
    (B : Subalgebra k Ω) : Set Ω := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.localHenselizationOver κ w B

abbrev movedGround {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (κ : Subfield Ω) {K : IntermediateField k Ω}
    (Q : K →ₐ[k] Ω) : Subfield Ω := (κ.comap (K.val : K →+* Ω)).map (Q : K →+* Ω)

abbrev groundComapSubfield {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (κ : Subfield Ω) (K : IntermediateField k Ω) :
    Subfield K := κ.comap (K.val : K →+* Ω)

def IsUniformlyNearId {Ω : Type u} [NormedField Ω] (κ : Subfield Ω) (g : Ω → Ω) : Prop := ∃ ρ : ℝ, ρ < 1 ∧ ∀ c ∈ κ, ‖g c - c‖ ≤ ρ

def IsGaussTuple {K : IntermediateField k Ω} (Q : K →ₐ[k] Ω) {N : ℕ} (a : Fin N → Ω) (r : Fin N → ℝ≥0) : Prop :=
  (∀ i, w (a i) = r i) ∧ ∀ (p : MvPolynomial (Fin N) K) (d : Fin N →₀ ℕ),
    w (Q (p.coeff d)) * ∏ i, r i ^ d i ≤ w (MvPolynomial.eval₂ (Q : K →+* Ω) a p)

def PreservesValuation {K : IntermediateField k Ω} (Q : K →ₐ[k] Ω) : Prop := ∀ f : K, w (Q f) = w (f : Ω)

structure EquivariantFamily (K : IntermediateField k Ω) where
  N : ℕ
  φ : (K →ₐ[k] Ω) → (Fin N → Ω) → (K →ₐ[k] Ω)
  φi : (K →ₐ[k] Ω) → (Fin N → Ω) → (K →ₐ[k] Ω)
  pts : ∀ Q a, PreservesValuation w Q → IsGaussTuple w Q a 1 → PreservesValuation w (φ Q a) ∧ IsGaussTuple w (φ Q a) a 1 ∧
    PreservesValuation w (φi Q a) ∧ IsGaussTuple w (φi Q a) a 1 ∧ φi (φ Q a) a = Q ∧ φ (φi Q a) a = Q
  alg : ∀ Q a, PreservesValuation w Q → IsGaussTuple w Q a 1 → ∀ f,
    φ Q a f ∈ Desingularization.henselization w (Q.fieldRange ⊔ adjoin k (Set.range a)) ∧ φi Q a f ∈ Desingularization.henselization w (Q.fieldRange ⊔ adjoin k (Set.range a))
  equi : ∀ (g : Ω ≃ₐ[k] Ω), (∀ z, w (g z) = w z) → ∀ Q a, PreservesValuation w Q → IsGaussTuple w Q a 1 →
    φ ((g : Ω →ₐ[k] Ω).comp Q) (fun i => g (a i)) = (g : Ω →ₐ[k] Ω).comp (φ Q a) ∧
    φi ((g : Ω →ₐ[k] Ω).comp Q) (fun i => g (a i)) = (g : Ω →ₐ[k] Ω).comp (φi Q a)

def HasLocalMonomializationAtThick (κ : Subfield Ω) (w : Valuation Ω ℝ≥0) (K₀ : IntermediateField k Ω) : Prop :=
  ∀ Q : K₀ →ₐ[k] Ω, Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsThick w Q.fieldRange → HasLocalMonomialization (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.movedGround κ Q) w Q.fieldRange

end Desingularization.LogResolution.PushedBall
