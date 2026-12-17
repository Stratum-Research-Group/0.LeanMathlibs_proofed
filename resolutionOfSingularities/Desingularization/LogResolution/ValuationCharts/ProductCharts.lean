import Desingularization.LogResolution.ValuationCharts.LocalUniformizationDescent
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts
open Desingularization.LogResolution.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K L : IntermediateField k Ω}

def IsProductChart (C : ValuationChart w K) (a : Ω) (C' : ValuationChart w L) : Prop :=
  C.R ≤ C'.R ∧ C'.IsMonomial a ∧ (∀ i, C'.IsMonomial (C.x i)) ∧
  (∀ A, C.HasMonomialDenominators A → ∀ f ∈ C'.R, C'.HasMonomialDenIn (A ⊔ Algebra.adjoin k {a}) f) ∧
  ∃ e : Option C.CoordinateIndex ≃ C'.CoordinateIndex, ∀ d, C'.IsDualDerivations d → ∀ τ : Option C.CoordinateIndex → L,
    (∀ o, (τ o : Ω) = Option.elim o a C.coords) →
    w (Matrix.det (Matrix.of fun i j => d (e j) (τ i) / Option.elim i a C.logNormalizer)) = 1

variable {F : Type u} [Field F] [Algebra k F] (v : Valuation F ℝ≥0)

def IsCentred (C : ValuationChart w K) (P : C.R →ₐ[k] F) : Prop :=
  ∀ f : C.R, v (P f) ≤ 1 ∧ (w f < 1 → v (P f) < 1)

def IsUniformlyClose (C : ValuationChart w K) (P Q : C.R →ₐ[k] F) : Prop := ∃ θ : ℝ≥0, θ < 1 ∧ ∀ f, v (Q f - P f) ≤ θ

def IsNear (C : ValuationChart w K) (P Q : C.R →ₐ[k] F) (δ : ℝ≥0) : Prop :=
  IsUniformlyClose v C P Q ∧ ∀ i (f n : C.R), (f : Ω) = C.coords i → (n : Ω) = C.logNormalizer i → v (Q f - P f) ≤ δ * v (P n)
end

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def ExistsExtensionOfNearPoint : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω), HasLocalMonomialization κ w K → ∀ (C : ValuationChart w K), C.IsCenterOfFiniteType κ →
  ∀ (hK : C.R ≤ K.toSubalgebra) (F : Type u) [Field F] [Algebra k F] (v : Valuation F ℝ≥0), IsCompleteValuation v →
  ∀ (P : K →ₐ[k] F) (Q : C.R →ₐ[k] F) (δ : ℝ≥0), (∀ f : K, v (P f) = w f) →
    IsNear v C (P.comp (Subalgebra.inclusion hK)) Q δ → δ < C.infLogJacobianNorm ^ 2 →
    ∃ Q' : K →ₐ[k] F, (∀ f : C.R, Q' ⟨f, hK f.2⟩ = Q f) ∧ ∀ f : K, v (Q' f - P f) * C.infLogJacobianNorm ≤ δ * v (P f)

def UniformlyCloseOfLinked : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω) (C : ValuationChart w K), C.IsCenterOfFiniteType κ →
  ∀ (F : Type u) [Field F] [Algebra k F] (v : Valuation F ℝ≥0) (P Q : C.R →ₐ[k] F), IsCentred v C P →
  (∀ f, v (Q f - P f) < 1) → (∃ θ : ℝ≥0, θ < 1 ∧ ∀ f : C.R, (f : Ω) ∈ κ → v (Q f - P f) ≤ θ) → IsUniformlyClose v C P Q

end Desingularization.LogResolution.LocalUniformizationCharts
