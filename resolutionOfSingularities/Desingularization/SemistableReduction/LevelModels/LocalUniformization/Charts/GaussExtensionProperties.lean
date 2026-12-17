import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselizationDescentProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K L : IntermediateField k Ω}

def IsProductChart (C : ValuationChart w K) (a : Ω) (C' : ValuationChart w L) : Prop :=
  C.R ≤ C'.R ∧ C'.IsMonomial a ∧ (∀ i, C'.IsMonomial (C.x i)) ∧
  (∀ A, C.HasMonomialDenominatorsOver A → ∀ f ∈ C'.R, C'.HasMonomialDenominator (A ⊔ Algebra.adjoin (groundValuationRing k w) {a}) f) ∧
  ∃ e : Option C.CoordinateIndex ≃ C'.CoordinateIndex, ∀ d, C'.IsDualDerivationBasis d → ∀ τ : Option C.CoordinateIndex → L,
    (∀ o, (τ o : Ω) = Option.elim o a C.coord) →
    w (Matrix.det (Matrix.of fun i j => d (e j) (τ i) / Option.elim i a C.logScale)) = 1

variable {F : Type u} [Field F] [Algebra k F] (v : Valuation F ℝ≥0)

def IsCentred (C : ValuationChart w K) (P : C.R →ₐ[groundValuationRing k w] F) : Prop :=
  ∀ f : C.R, v (P f) ≤ 1 ∧ (w f < 1 → v (P f) < 1)

def IsNear (C : ValuationChart w K) (P Q : C.R →ₐ[groundValuationRing k w] F) (δ : ℝ≥0) : Prop :=
  (∀ f, v (Q f - P f) < 1) ∧ ∀ i (f n : C.R), (f : Ω) = C.coord i → (n : Ω) = C.logScale i →
    v (Q f - P f) ≤ δ * v (P n)
end

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def LogJacobianExistsAndMultiplicative : Prop :=
  ∀ (K : IntermediateField k Ω) (C C' : ValuationChart w K), C.IsRefinedBy C' → (∃ J, C.IsLogJacobian C' J) ∧
    ∀ J, C.IsLogJacobian C' J → C'.IsMonomial J ∧ J ∈ C'.R ∧ (∀ J', C.IsLogJacobian C' J' → J' = J ∨ J' = -J) ∧
      ∀ (C'' : ValuationChart w K) (J' J'' : Ω), C'.IsLogJacobian C'' J' → C.IsLogJacobian C'' J'' →
        J'' = J * J' ∨ J'' = -(J * J')

def RatRankResTrdegOfGaussExtension : Prop :=
  ∀ (K : IntermediateField k Ω) (a : Ω), Algebra.EssFiniteType k K → IsGaussVariable w K a → Transcendental K a ∧
    ((∀ n : ℕ, 0 < n → ∀ h ∈ K, w a ^ n ≠ w h) →
      rationalRank k (restrictValuation w (K ⊔ k⟮a⟯)) = rationalRank k (restrictValuation w K) + 1 ∧
      residueTrdeg k (restrictValuation w (K ⊔ k⟮a⟯)) = residueTrdeg k (restrictValuation w K)) ∧
    ((∃ n : ℕ, 0 < n ∧ ∃ h ∈ K, w a ^ n = w h) →
      rationalRank k (restrictValuation w (K ⊔ k⟮a⟯)) = rationalRank k (restrictValuation w K) ∧
      residueTrdeg k (restrictValuation w (K ⊔ k⟮a⟯)) = residueTrdeg k (restrictValuation w K) + 1)

def ExistsProductChart : Prop :=
  ∀ (K : IntermediateField k Ω) (C : ValuationChart w K) (a : Ω), IsGaussVariable w K a →
    ∀ S : Finset (Option (Fin C.r) → ℤ), ∃ C' : ValuationChart w (K ⊔ k⟮a⟯), IsProductChart C a C' ∧
      ∀ n ∈ S, C'.IsAdaptedMonomial (laurentMonomial (fun o => Option.elim o a C.x) n)

def ProductChartsCofinal : Prop :=
  ∀ (K : IntermediateField k Ω) (a : Ω), IsGaussVariable w K a → HasMonomialLocalUniformization w K → ∀ (C₀ : ValuationChart w K)
    (A' : Subalgebra (groundValuationRing k w) Ω), IsAffineModel w (K ⊔ k⟮a⟯) A' → ∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ K ⊔ k⟮a⟯ ∧ ψ ≠ 0) →
    ∃ (C : ValuationChart w K) (C' : ValuationChart w (K ⊔ k⟮a⟯)), C₀.IsRefinedBy C ∧ IsProductChart C a C' ∧ C'.HasMonomialDenominatorsOver A' ∧
      ∀ ψ ∈ Ψ, C'.IsAdaptedMonomial ψ

def ExpNegEpsMonotoneInGaussExtension : Prop :=
  ∀ (K : IntermediateField k Ω) (a : Ω), IsGaussVariable w K a → HasMonomialLocalUniformization w K → ∀ (C : ValuationChart w K)
    (C' : ValuationChart w (K ⊔ k⟮a⟯)), IsProductChart C a C' → C.expNegEps ≤ C'.expNegEps

def ExistsUniquePointWithCoordinates : Prop :=
  ∀ (K : IntermediateField k Ω) (C : ValuationChart w K) (F : Type u) [Field F] [Algebra k F] [IsAlgClosed F]
    (v : Valuation F ℝ≥0) (P : C.R →ₐ[groundValuationRing k w] F), IsCentred v C P → ∀ T : C.CoordinateIndex → F,
    (∀ i (f n : C.R), (f : Ω) = C.coord i → (n : Ω) = C.logScale i → v (T i - P f) < v (P n)) →
    ∃! Q : C.R →ₐ[groundValuationRing k w] F, (∀ i (f : C.R), (f : Ω) = C.coord i → Q f = T i) ∧ ∀ f, v (Q f - P f) < 1

def NearPointsLipschitz : Prop :=
  ∀ (K : IntermediateField k Ω) (C : ValuationChart w K) (F : Type u) [Field F] [Algebra k F]
    (v : Valuation F ℝ≥0) (P Q : C.R →ₐ[groundValuationRing k w] F) (δ : ℝ≥0), IsCentred v C P → IsNear v C P Q δ → δ < 1 →
    (∀ f, v (Q f - P f) ≤ δ) ∧ ∀ f : C.R, C.IsMonomial f → v (Q f - P f) ≤ δ * v (P f)

def NearPointExtendsToField : Prop :=
  ∀ (K : IntermediateField k Ω), HasMonomialLocalUniformization w K → ∀ (C : ValuationChart w K)
    (F : Type u) [Field F] [Algebra k F] [IsAlgClosed F] (v : Valuation F ℝ≥0) (P : K →ₐ[k] F)
    (P₀ Q : C.R →ₐ[groundValuationRing k w] F) (δ : ℝ≥0), (∀ f : K, v (P f) = w f) →
    (∀ (f : C.R) (g : K), (f : Ω) = g → P₀ f = P g) →
    IsNear v C P₀ Q δ → δ < C.expNegEps ^ 2 →
    ∃ Q' : K →ₐ[k] F, (∀ (f : C.R) (g : K), (f : Ω) = g → Q' g = Q f) ∧
      ∀ f : K, v (Q' f - P f) * C.expNegEps ≤ δ * v (P f)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
