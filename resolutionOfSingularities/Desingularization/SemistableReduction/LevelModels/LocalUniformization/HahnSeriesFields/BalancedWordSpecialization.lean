import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
open Set
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u v w x

def IsBalanced {I : Type*} {M : ℕ} (sh : List (((I × Bool) × Fin M) ⊕ Bool)) : Prop :=
  (sh.map (Sum.map (fun t : (I × Bool) × Fin M => ((t.1.1, !t.1.2), t.2)) id)).Perm sh

def ExistsBalancedGroupWord : Prop :=
  ∀ (k : Type u) (κ : Type v) (𝒜 Y Ξ : Type w) (I : Type x) [Field k] [Field κ] [Algebra k κ]
    [IsAlgClosed κ] [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] (N n : ℕ)
    (S : MoveSystem k κ 𝒜 Y Ξ I N n), ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ →
    (∀ i, S.HasComposableMoves i) → S.ConnectedSubgroupsNilpotent → ∀ (i₀ : I) (j₀ : Fin N) (R : S.AdditiveFamily i₀ j₀),
    ∃ (M : ℕ) (sh : List (((I × Bool) × Fin M) ⊕ Bool)), IsBalanced sh ∧
      (∀ y α, IsGenericBlock k (S.L (S.xi y)) α →
        (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
        (∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y)) ∧
        (∃ s, S.evalShape R sh α s y ≠ y) ∧
        (∀ β s t, IsGenericBlock k (S.L (S.xi y)) β →
          S.evalShape R sh α s (S.evalShape R sh β t y) = S.evalShape R sh β t (S.evalShape R sh α s y)) ∧
        ∀ i b s, S.IsGradedTrivialFamily i → S.IsLegal y b →
          S.evalShape R sh α s (S.mv (i, true) b y) = S.mv (i, true) b (S.evalShape R sh α s y)) ∧
      ∀ (i : I) (y : Y) (c : Fin N → κ) (B : Set κ), S.IsLegal y c →
        (AlgebraicIndependent.matroid k κ).IsRkFinite B → (S.L (S.xi y) : Set κ) ⊆ B →
        range c ⊆ B →
        (∀ α, IsGenericBlock k B α → ∃ α', IsGenericBlock k B α' ∧ ∀ s y', S.xi y' = S.xi y →
          S.evalShape R sh α s (S.mv (i, true) c y') = S.mv (i, true) c (S.evalShape R sh α' s y')) ∧
        (∀ α', IsGenericBlock k B α' → ∃ α, IsGenericBlock k B α ∧ ∀ s y', S.xi y' = S.xi y →
          S.evalShape R sh α s (S.mv (i, true) c y') = S.mv (i, true) c (S.evalShape R sh α' s y'))

def ExistsOneParameterWordFlow : Prop :=
  ∀ (k : Type u) (κ : Type u) (𝒜 Y Ξ : Type w) (I : Type x) [Field k] [Infinite k] [Field κ]
    [Algebra k κ] [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [Group 𝒜] [MulAction 𝒜 Y]
    [MulAction 𝒜 Ξ] [Nonempty Y] (N n : ℕ) (S : MoveSystem k κ 𝒜 Y Ξ I N n),
    ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ →
    (∀ i, S.HasComposableMoves i) → S.ConnectedSubgroupsNilpotent → ∀ (i₀ : I) (j₀ : Fin N) (R : S.AdditiveFamily i₀ j₀)
    (X : ∀ (M : ℕ) (_ : List (((I × Bool) × Fin M) ⊕ Bool)),
      (∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))) →
      (∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀) → Prop),
    (∀ (M : ℕ) (sh : List (((I × Bool) × Fin M) ⊕ Bool)), IsBalanced sh →
      (∀ y α, IsGenericBlock k (S.L (S.xi y)) α →
        (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
        ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y)) →
      ∃ u h, IsEquivariantExtension S R sh u h ∧ X M sh u h) →
    ∃ (M : ℕ) (sh : List (((I × Bool) × Fin M) ⊕ Bool)) (u : _) (h : _) (_ : IsEquivariantExtension S R sh u h)
      (e : ℕ) (α : Fin e → Fin (M * N) → k) (Θ : (Fin e → κ) → Y → Y), X M sh u h ∧ 1 ≤ e ∧
      (∀ y₀ j, MvPolynomial.aeval (fun i => algebraMap k κ (α j i)) (u y₀) ≠ 0) ∧
      (∀ y₀ s (y : S.Fiber y₀), Θ s y.1 =
        ((wordEval (h y₀) (fun _ => 1) (fun j i => algebraMap k κ (α j i)) s).1 y).1) ∧
      (∀ s t y, Θ (s + t) y = Θ s (Θ t y)) ∧ (∀ y, ∃ s, Θ s y ≠ y) ∧
      (∀ i b s y, S.IsGradedTrivialFamily i → S.IsLegal y b →
        Θ s (S.mv (i, true) b y) = S.mv (i, true) b (Θ s y)) ∧
      ∀ (i : I) (y : Y) (b : Fin N → κ), S.IsLegal y b →
        ∃ (ψ : Fin e → Fin e ⊕ Fin e → Polynomial κ) (D : Fin e → ℕ)
          (a₁ a₂ : Matrix (Fin e) (Fin e) κ) (C : Subgroup (Multiplicative (Fin e ⊕ Fin e → κ))),
          (∀ l j, CoeffsMem (S.L (S.xi y) ⊔ IntermediateField.adjoin k (range b) :
            IntermediateField k κ) (ψ l j)) ∧ IsUnit a₁ ∧ IsUnit a₂ ∧
          (∀ l j, (ψ l j).natDegree ≤ D l) ∧
          (∀ l j, (ψ l (Sum.inl j)).coeff (D l) = a₁ l j ^ p ^ D l ∧
            (ψ l (Sum.inr j)).coeff (D l) = a₂ l j ^ p ^ D l) ∧
          IsConnectedSubgroup (κ ≃ₐ[k] κ) (AlgebraicIndependent.matroid k κ) C ∧
          (∀ z, (∀ l, evalCharacter p (ψ l) z = 0) ↔ Multiplicative.ofAdd z ∈ C) ∧
          ∀ z y', Multiplicative.ofAdd z ∈ C → S.xi y' = S.xi y →
            Θ (fun j => z (Sum.inl j)) (S.mv (i, true) b y') =
              S.mv (i, true) b (Θ (fun j => z (Sum.inr j)) y')

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]

def GaussPointFamily.HasHenselianShape {E : Type*} [NormedField E] [Algebra k E] {v : AbsoluteValue K ℝ} {N : ℕ}
    (T : GaussPointFamily k E v N) : Prop :=
  ∀ x : E, ‖x‖ ≤ 1 → ∃ (θ θ₀ : E) (G P₁ P₂ : Polynomial E),
    (∀ i, G.coeff i ∈ IntermediateField.adjoin k (range T.ι ∪ range T.a) ∧ ‖G.coeff i‖ ≤ 1) ∧
    (∀ i, P₁.coeff i ∈ IntermediateField.adjoin k (range T.ι ∪ range T.a) ∧ ‖P₁.coeff i‖ ≤ 1) ∧
    (∀ i, P₂.coeff i ∈ IntermediateField.adjoin k (range T.ι ∪ range T.a) ∧ ‖P₂.coeff i‖ ≤ 1) ∧
    θ₀ ∈ IntermediateField.adjoin k (range T.ι ∪ range T.a) ∧ ‖θ₀‖ ≤ 1 ∧ ‖θ - θ₀‖ < 1 ∧
    G.eval θ = 0 ∧ ‖G.derivative.eval θ‖ = 1 ∧ ‖P₂.eval θ‖ = 1 ∧ x = P₁.eval θ / P₂.eval θ

def WordSpecializationIsLetter {k₀ k K κ : Type u} [Field k₀] [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k₀ κ]
    [Algebra k (AbsorbingWords.RealHahnSeriesField κ)] {I : Type*} {v : AbsoluteValue K ℝ} (v' : Valuation K ℝ≥0) {N n : ℕ} {E : I → Type*}
    [∀ i, NormedField (E i)] [∀ i, Algebra k (E i)] (T : ∀ i, GaussPointFamily k (E i) v N) (i₀ : I)
    (S : MoveSystem k₀ κ (isometries k (AbsorbingWords.RealHahnSeriesField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N n) (M : ℕ)
    (u : ∀ y₀ : PointClass k κ v, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀)))
    (h : ∀ y₀ : PointClass k κ v, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀) : Prop :=
  ∀ α : Fin (M * N) → k₀, (∀ y₀, MvPolynomial.aeval (fun i => algebraMap k₀ κ (α i)) (u y₀) ≠ 0) →
    ∃ ℓ ℓi : EntireLetter k v' (AbsorbingWords.RealHahnSeriesField κ) 1, PreservesGradedClass ℓ ∧ PreservesGradedClass ℓi ∧ AreInverseLetters ℓ ℓi ∧
      (∀ P hP (s : AbsorbingWords.RealHahnSeriesField κ), ‖s‖ ≤ 1 → ∃ hQ,
        ((h (pointClass P hP) (fun i => algebraMap k₀ κ (α i)) (s.coeff 0)).1 ⟨pointClass P hP, rfl⟩).1 =
          pointClass (ℓ.act P ![s]) hQ) ∧
      ∀ f : K, (∀ i, ∃ χ : (Fin N → AbsorbingWords.RealHahnSeriesField κ) → AbsorbingWords.RealHahnSeriesField κ, ∀ Q ∈ pointsOverValuation k κ v, ∀ a' Q',
          (T i).IsMove true a' Q Q' → Q' f = Q f * χ a') → (T i₀).Φ ((T i₀).ι f) = (T i₀).ι f →
        ∀ P ∈ pointsOverValuation k κ v, ∀ s, (∀ i, ‖s i‖ ≤ 1) → ℓ.act P s f = P f ∧ ℓi.act P s f = P f

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
