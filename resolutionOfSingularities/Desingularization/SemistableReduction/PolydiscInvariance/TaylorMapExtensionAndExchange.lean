import Desingularization.SemistableReduction.PolydiscInvariance.WeightedBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable (k : Type u) [Field k]

def TranscendenceBasisExchange : Prop := ∀ {L : Type u} [Field L] [Algebra k L] (F : IntermediateField k L) {σ : Type} [Fintype σ] {e : ℕ}
  (a : σ → L) (v : Fin e → L), AlgebraicIndependent F a → AlgebraicIndependent F v →
  (∀ j, IsSeparable (IntermediateField.adjoin F (Set.range a)) (v j)) →
  ∃ (I : Set σ) (J : Fin e ≃ (Iᶜ : Set σ)) (n : ℕ),
    AlgebraicIndependent (IntermediateField.adjoin k ((F : Set L) ∪ a '' I)) v ∧
    (∀ j, IsSeparable (IntermediateField.adjoin k (((IntermediateField.adjoin k ((F : Set L) ∪ a '' I)) : Set L) ∪
      Set.range v)) (a (J j) ^ (ringExpChar L ^ n))) ∧
    (∀ j, IsSeparable (IntermediateField.adjoin k (((IntermediateField.adjoin k ((F : Set L) ∪ a '' I)) : Set L) ∪
      Set.range fun j => a (J j) ^ (ringExpChar L ^ n))) (v j ^ (ringExpChar L ^ n)))

def TaylorMapExtension : Prop := ∀ {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Desingularization.LogRegularModels.SeminormPoint k Ω), w.R = ⊤ → ∀ (K' : IntermediateField k Ω) {e : ℕ}
  (y β : Fin e → Ω), AlgebraicIndependent K' y →
  (∀ j, IsSeparable (IntermediateField.adjoin k ((K' : Set Ω) ∪ Set.range y)) (β j)) →
  ∃ (ν : IntermediateField.adjoin k ((K' : Set Ω) ∪ Set.range y ∪ Set.range β) →ₐ[k] MvPowerSeries (Fin e) Ω) (r : ℝ),
    0 < r ∧ (∀ x, constantCoeff (ν x) = (x : Ω)) ∧
    (∀ x (hx : x ∈ K'), ν ⟨x, IntermediateField.subset_adjoin k _ (Or.inl (Or.inl hx))⟩ = C x) ∧
    (∀ j, ν ⟨y j, IntermediateField.subset_adjoin k _ (Or.inl (Or.inr ⟨j, rfl⟩))⟩ = C (y j) + X j) ∧
    ∀ j, IsBoundedOnPolydisc w (fun _ => r) (ν ⟨β j, IntermediateField.subset_adjoin k _ (Or.inr ⟨j, rfl⟩)⟩ - C (β j)) 1
end Desingularization.SemistableReduction.CubeTranslations
