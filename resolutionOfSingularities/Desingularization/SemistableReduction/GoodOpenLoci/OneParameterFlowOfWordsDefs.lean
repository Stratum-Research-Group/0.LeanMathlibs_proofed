import Desingularization.SemistableReduction.EquivariantFamilies.RealizationByPointActions
open Set

namespace Desingularization.SemistableReduction.OneParameterFlows
open Desingularization.SemistableReduction.EquivariantActions Desingularization.AbsorbingWords
universe u w x

def ExistsOneParameterFlowOfWords : Prop :=
  ∀ (k : Type u) (κ : Type u) (𝒜 Y Ξ : Type w) (I : Type x) [Field k] [Field κ]
    [Algebra k κ] [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [Group 𝒜] [MulAction 𝒜 Y]
    [MulAction 𝒜 Ξ] [Nonempty Y] (N n : ℕ) (S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n)
    (k₀ : Type u) [Field k₀] [Infinite k₀] (ι : ∀ y : Y, k₀ →+* S.L (S.xi y)),
    (∀ y y' c, S.xi y = S.xi y' → (ι y c : κ) = ι y' c) →
    (∀ (g : 𝒜) y c, S.res g (ι y c : κ) = ι (g • y) c) →
    ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ →
    (∀ i, S.MovesCompose i) → S.ConnectedNilpotent → ∀ (i₀ : I) (j₀ : Fin N) (R : S.AdditiveFamily i₀ j₀)
    (X : ∀ (M : ℕ) (_ : List (((I × Bool) × Fin M) ⊕ Bool)),
      (∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))) →
      (∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀) → Prop),
    (∀ (M : ℕ) (sh : List (((I × Bool) × Fin M) ⊕ Bool)), IsBalanced sh →
      (∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α →
        (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
        ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y)) →
      ∃ u h, ExtendsEquivariantly S R sh u h ∧ X M sh u h) →
    ∃ (M : ℕ) (sh : List (((I × Bool) × Fin M) ⊕ Bool)) (u : _) (h : _) (_ : ExtendsEquivariantly S R sh u h)
      (e : ℕ) (α : Fin e → Fin (M * N) → k₀) (Θ : (Fin e → κ) → Y → Y), X M sh u h ∧ 1 ≤ e ∧
      (∀ y₀ j, MvPolynomial.aeval (fun i => (ι y₀ (α j i) : κ)) (u y₀) ≠ 0) ∧
      (∀ y₀ s (y : S.Fiber y₀), Θ s y.1 =
        ((Desingularization.AbsorbingWords.valueWord (h y₀) (fun _ => 1) (fun j i => (ι y₀ (α j i) : κ)) s).1 y).1) ∧
      (∀ s t y, Θ (s + t) y = Θ s (Θ t y)) ∧ (∀ y, ∃ s, Θ s y ≠ y) ∧
      (∀ i b s y, S.MovePreservesIndex i → S.IsLegal y b →
        Θ s (S.mv (i, true) b y) = S.mv (i, true) b (Θ s y)) ∧
      ∀ (i : I) (y : Y) (b : Fin N → κ), S.IsLegal y b →
        ∃ (ψ : Fin e → Fin e ⊕ Fin e → Polynomial κ) (D : Fin e → ℕ)
          (a₁ a₂ : Matrix (Fin e) (Fin e) κ) (C : Subgroup (Multiplicative (Fin e ⊕ Fin e → κ))),
          (∀ l j, Desingularization.AbsorbingWords.CoeffsMem (S.L (S.xi y) ⊔ IntermediateField.adjoin k (range b) :
            IntermediateField k κ) (ψ l j)) ∧ IsUnit a₁ ∧ IsUnit a₂ ∧
          (∀ l j, (ψ l j).natDegree ≤ D l) ∧
          (∀ l j, (ψ l (Sum.inl j)).coeff (D l) = a₁ l j ^ p ^ D l ∧
            (ψ l (Sum.inr j)).coeff (D l) = a₂ l j ^ p ^ D l) ∧
          Desingularization.AbsorbingWords.IsConnected (κ ≃ₐ[k] κ) (AlgebraicIndependent.matroid k κ) C ∧
          (∀ z, (∀ l, Desingularization.AbsorbingWords.characterEval p (ψ l) z = 0) ↔ Multiplicative.ofAdd z ∈ C) ∧
          ∀ z y', Multiplicative.ofAdd z ∈ C → S.xi y' = S.xi y →
            Θ (fun j => z (Sum.inl j)) (S.mv (i, true) b y') =
              S.mv (i, true) b (Θ (fun j => z (Sum.inr j)) y')

end Desingularization.SemistableReduction.OneParameterFlows
