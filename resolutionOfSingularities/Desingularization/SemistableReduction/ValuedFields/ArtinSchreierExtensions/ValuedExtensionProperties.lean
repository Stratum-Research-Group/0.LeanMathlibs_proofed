import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)

def ValuedTowerProperties : Prop :=
  ∀ (C : IntermediateField k Ω) (T : Ω), IsAlgClosed C → typeFourPoint w C T →
    (∀ s : ℝ≥0, LocalUniformization.dist w T C < s → ∃ c ∈ C, w (T - c) < s) ∧
    (∀ G : Polynomial Ω, G ≠ 0 → (∀ i, G.coeff i ∈ C) → ∃ s : ℝ≥0, LocalUniformization.dist w T C < s ∧
      ∀ c ∈ C, w (T - c) < s → w (G.eval c - G.eval T) < w (G.eval T)) ∧
    (∀ a ∈ henselization w (C ⊔ k⟮T⟯), ∀ ε : ℝ≥0, 0 < ε → ∃ G : Polynomial Ω, (∀ i, G.coeff i ∈ C) ∧
      w (a - G.eval T) < ε) ∧
    (∀ a ∈ henselization w (C ⊔ k⟮T⟯), a ≠ 0 → ∃ c ∈ C, w (a - c) < w a)

def ArtinSchreierExtension : Prop :=
  ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharP C p] (P : Polynomial C),
    ∃ (N J : ℕ) (b : ℕ → C → C) (B : ℕ → Polynomial C),
      (∀ i c, b i c ^ p ^ J = (B i).eval c) ∧ (∀ i c, (p ∣ i ∨ N < i) → b i c = 0) ∧
      (∀ c, ∃ R : Polynomial C,
        P = (∑ i ∈ Finset.range (N + 1), Polynomial.C (b i c) * (X - Polynomial.C c) ^ i) + R ^ p - R) ∧
      ∀ c c', ∃ ρ : ℕ → C, b 1 c' = ∑ j ∈ Finset.range (J + 1), ρ j ∧ ∀ j, ρ j ^ p ^ j =
        (hasseDeriv (p ^ j)
          (∑ i ∈ Finset.range (N + 1), Polynomial.C (b i c) * (X - Polynomial.C c) ^ i)).eval c'

def ValuedFieldTower : Prop :=
  ∀ (C F : IntermediateField k Ω) (T : Ω) (s : Finset Ω), IsAlgClosed C → typeFourPoint w C T →
    (F : Set Ω) = henselization w (C ⊔ k⟮T⟯) → (∀ a ∈ s, IsSeparable F a) →
    ∃ T₁ : Ω, typeFourPoint w C T₁ ∧
      ((F ⊔ adjoin k (↑s : Set Ω) : IntermediateField k Ω) : Set Ω) = henselization w (C ⊔ k⟮T₁⟯)

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
