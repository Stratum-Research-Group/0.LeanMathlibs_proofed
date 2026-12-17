import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussExtensionProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

def IsInUnitBall (w : Valuation Ω ℝ≥0) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) {r : ℕ} (x : Fin r → Ω) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] Ω) : Prop :=
  (∀ f : S, w (π f - f) < 1) ∧ ∀ i (f : S), (f : Ω) = x i → w (π f - f) < w (x i)

def IsToricRefinement (C C' : ValuationChart w K) : Prop :=
  C.IsRefinedBy C' ∧ (∀ i, ∃ (γ : k) (a : Fin C.r → ℤ), γ ≠ 0 ∧ C'.x i = algebraMap k Ω γ * laurentMonomial C.x a) ∧
    C'.HasParameters C'.x C.y ∧ C'.HasResidueCoordinates C.W ∧
    C'.R = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (insert C'.x0 (Set.range C'.x))) ∧
    (∀ i, ∃ (c : k) (a₀ : ℕ) (a : Fin C'.r → ℕ), w (algebraMap k Ω c) ≤ 1 ∧
      C.x i = algebraMap k Ω c * C'.x0 ^ a₀ * ∏ j, C'.x j ^ a j) ∧
    ∃ (c : k) (a₀ : ℕ) (a : Fin C'.r → ℕ), w (algebraMap k Ω c) ≤ 1 ∧
      C.x0 = algebraMap k Ω c * C'.x0 ^ a₀ * ∏ j, C'.x j ^ a j

def IsStableUnder (C : ValuationChart w K) {N : ℕ} (a : Fin N → Ω) (g : Ω ≃ₐ[k] Ω) : Prop :=
  g '' localHenselization w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a)) = localHenselization w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a)) ∧
    ∀ i, g (C.x i) / C.x i ∈ localHenselization w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a))
end

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def MonomialOfConstantNormOnBall : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart w K) (s₁ : Finset C.R)
  (s₂ : Finset (C.R × k × (Fin C.r → ℤ))),
  (∀ g ∈ s₁, (g : Ω) ≠ 0 ∧ ∀ π, IsInUnitBall w C.R C.x π → w (π g) = w (g : Ω)) →
  (∀ p ∈ s₂, p.2.1 ≠ 0 ∧ ∀ π, IsInUnitBall w C.R C.x π → w (π p.1) ≤ w (algebraMap k Ω p.2.1 * laurentMonomial C.x p.2.2)) →
  ∃ C' : ValuationChart w K, IsToricRefinement C C' ∧ (∀ g ∈ s₁, C'.IsAdaptedMonomial (g : Ω)) ∧
    ∀ p ∈ s₂, (p.1 : Ω) / (algebraMap k Ω p.2.1 * laurentMonomial C.x p.2.2) ∈ C'.R

def ExistsToricRefinementEventuallyStable : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart w K) (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) (N : ℕ) (a : Fin N → Ω)
  (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) (n : ℕ) (g : Fin n → Ω ≃ₐ[k] Ω), IsGaussTuple w K.val a 1 → C.HasMonomialDenominatorsOver A →
  (S : Set Ω) = localHenselization w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a)) →
  (∀ t, (∀ z, w (g t z) = w z) ∧ ∀ i, g t (a i) = a i) →
  (∀ t, ∀ h ∈ ({g t, (g t).symm} : Set (Ω ≃ₐ[k] Ω)), (∀ f ∈ A, h f ∈ S) ∧
    ∀ π, IsInUnitBall w S C.x π → ∀ m ∈ A, ∀ μ ∈ A, C.IsMonomial μ → m / μ ∈ C.R → ∀ m' μ' : S,
      (m' : Ω) = h m → (μ' : Ω) = h μ → w (π μ') = w μ ∧ w (π m') ≤ w μ) →
  ∃ C' : ValuationChart w K, IsToricRefinement C C' ∧ ∀ C'' : ValuationChart w K, (C'' = C' ∨ IsToricRefinement C' C'') → ∀ t, IsStableUnder C'' a (g t)

def ExistsStableToricRefinement : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart w K) (N : ℕ) (a : Fin N → Ω) (n : ℕ)
  (g : Fin n → Ω ≃ₐ[k] Ω), C.c = 0 → IsGaussTuple w K.val a 1 →
  (∀ t, (∀ z, w (g t z) = w z) ∧ (∀ i, g t (a i) = a i) ∧ (∀ f ∈ K, w (g t f) = w f) ∧
    g t '' henselization w (K ⊔ adjoin k (Set.range a)) = henselization w (K ⊔ adjoin k (Set.range a))) →
  ∃ C' : ValuationChart w K, IsToricRefinement C C' ∧ ∀ t, IsStableUnder C' a (g t)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
