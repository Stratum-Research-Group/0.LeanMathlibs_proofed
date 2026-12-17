import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ValuationChart
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

def ExistsPositiveBasis : Prop :=
  ∀ (r : ℕ) (g : Fin r → ℝ), LinearIndependent ℤ g → ∀ S : Finset (Fin r → ℤ),
    (∀ a ∈ S, 0 < ∑ i, (a i : ℝ) * g i) →
    ∃ b : Module.Basis (Fin r) ℤ (Fin r → ℤ), (∀ j, 0 < ∑ i, (b j i : ℝ) * g i) ∧
      ∀ a ∈ S, ∀ j, 0 < b.repr a j

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def AbhyankarInequality : Prop :=
  ∀ K : IntermediateField k Ω, Algebra.EssFiniteType k K →
    ((∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) →
    BddAbove {m | ∃ x : Fin m → K, ValuesMulIndependent k (restrictValuation w K) x} ∧
    BddAbove {m | ∃ W : Fin m → K, ResiduesAlgebraicIndependent k (restrictValuation w K) W} ∧
    ((rationalRank k (restrictValuation w K) + residueTrdeg k (restrictValuation w K) : ℕ) : Cardinal.{u}) ≤ Algebra.trdeg k K

variable {k Ω w} in
noncomputable def ValuationChart.baseAlgebra {K : IntermediateField k Ω} (C : ValuationChart w K) : Subalgebra (groundValuationRing k w) Ω :=
  Algebra.adjoin (groundValuationRing k w) (insert C.x0 (Set.range C.coord))

def StandardEtaleForm : Prop :=
  ∀ (K : IntermediateField k Ω) (C : ValuationChart w K), AlgebraicIndependent k C.coord ∧
    ∃ (θ : Ω) (G : Polynomial Ω), G.Monic ∧ (∀ i, G.coeff i ∈ C.baseAlgebra) ∧ G.eval θ = 0 ∧
      w ((derivative G).eval θ) = 1 ∧
      (∀ F : Polynomial Ω, (∀ i, F.coeff i ∈ C.baseAlgebra) → F.eval θ = 0 →
        ∃ Q : Polynomial Ω, (∀ i, Q.coeff i ∈ C.baseAlgebra) ∧ F = G * Q) ∧
      (C.R : Set Ω) = localizationAtCenter w (C.baseAlgebra ⊔ Algebra.adjoin (groundValuationRing k w) {θ})

def LocalUniformizationOneRingDirected : Prop :=
  ∀ K : IntermediateField k Ω, (∀ A₀, IsAffineModel w K A₀ →
    (∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0) → ∃ C : ValuationChart w K, C.HasMonomialDenominatorsOver A₀ ∧ ∀ ψ ∈ Ψ, C.IsMonomial ψ) →
    HasMonomialLocalUniformization w K) ∧ (HasMonomialLocalUniformization w K → ∀ C₁ C₂ : ValuationChart w K, ∃ C : ValuationChart w K, C₁.IsRefinedBy C ∧ C₂.IsRefinedBy C)

def LogJacobianMonomialMultiplicative : Prop :=
  ∀ (K : IntermediateField k Ω), HasMonomialLocalUniformization w K → ∀ (C C' : ValuationChart w K), C.IsRefinedBy C' →
    ∃ J, C.IsLogJacobian C' J ∧ C'.IsMonomial J ∧ J ∈ C'.R ∧ C.expNegEps = w J * C'.expNegEps

def LocalUniformizationGaussExtension : Prop :=
  ∀ (K : IntermediateField k Ω) (a : Ω), Algebra.EssFiniteType k K → IsGaussVariable w K a → HasMonomialLocalUniformization w K →
    HasMonomialLocalUniformization w (K ⊔ k⟮a⟯) ∧ (IsFull w K → IsFull w (K ⊔ k⟮a⟯))

def PointLiftingAlongRefinement : Prop :=
  ∀ (K : IntermediateField k Ω) (C C' : ValuationChart w K) (hle : C.R ≤ C'.R), C.IsRefinedBy C' →
    ∀ (J : C'.R), C.IsLogJacobian C' J →
    ∀ (F : Type u) [Field F] [Algebra k F] [IsAlgClosed F] (v : Valuation F ℝ≥0)
      (P : C'.R →ₐ[groundValuationRing k w] F) (Q : C.R →ₐ[groundValuationRing k w] F) (δ : ℝ≥0),
      (∀ f : C'.R, v (P f) ≤ 1 ∧ (w f < 1 → v (P f) < 1)) →
      (∀ i (f : C'.R), (f : Ω) = C'.x i → P f ≠ 0) →
      (∀ f : C.R, v (Q f - P ⟨f, hle f.2⟩) < 1) →
      (∀ i (f n : C.R), (f : Ω) = C.coord i → (n : Ω) = C.logScale i →
        v (Q f - P ⟨f, hle f.2⟩) ≤ δ * v (P ⟨n, hle n.2⟩)) →
      δ < v (P J) ^ 2 →
      ∃ Q' : C'.R →ₐ[groundValuationRing k w] F, (∀ f : C.R, Q' ⟨f, hle f.2⟩ = Q f) ∧ (∀ f, v (Q' f - P f) < 1) ∧
        ∀ i (f n : C'.R), (f : Ω) = C'.coord i → (n : Ω) = C'.logScale i →
          v (Q' f - P f) * v (P J) ≤ δ * v (P n)

def HenselizationProperties : Prop :=
  ∀ F : IntermediateField k Ω,
    (∃ E : IntermediateField k Ω, (E : Set Ω) = henselization w F ∧ IsConjugateInvariantValuation w E ∧ IsImmediate w F E) ∧
    (IsConjugateInvariantValuation w F → henselization w F = F ∧ ∀ L, F ≤ L → (∀ a ∈ L, IsIntegral F a) → IsConjugateInvariantValuation w L) ∧
    (∀ (G : Polynomial Ω) (θ₀ : Ω), (∀ i, G.coeff i ∈ henselization w F ∧ w (G.coeff i) ≤ 1) → θ₀ ∈ henselization w F →
      w θ₀ ≤ 1 → w (G.eval θ₀) < w ((derivative G).eval θ₀) ^ 2 →
      ∃ θ ∈ henselization w F, G.eval θ = 0 ∧ w (θ - θ₀) < w ((derivative G).eval θ₀)) ∧
    (∀ s : Finset Ω, (↑s : Set Ω) ⊆ henselization w F → ∃ (A : Subalgebra (groundValuationRing k w) Ω) (G : Polynomial Ω) (θ₀ θ : Ω),
      (∀ f ∈ A, f ∈ F) ∧ (∀ f ∈ A, w f ≤ 1) ∧ IsHenselRoot w A G θ₀ θ ∧ ∀ a ∈ s, a ∈ F ⊔ k⟮θ⟯)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
