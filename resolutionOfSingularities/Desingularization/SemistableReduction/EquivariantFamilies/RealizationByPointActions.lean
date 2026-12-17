import Desingularization.SemistableReduction.EquivariantFamilies.ThetaActions
open Set
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u v w x

def IsBalanced {I : Type*} {M : ℕ} (sh : List (((I × Bool) × Fin M) ⊕ Bool)) : Prop :=
  (sh.map (Sum.map (fun t : (I × Bool) × Fin M => ((t.1.1, !t.1.2), t.2)) id)).Perm sh

def ExistsBalancedCommutingShape : Prop :=
  ∀ (k : Type u) (κ : Type v) (𝒜 Y Ξ : Type w) (I : Type x) [Field k] [Field κ] [Algebra k κ]
    [IsAlgClosed κ] [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] (N n : ℕ)
    (S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n), ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ →
    (∀ i, S.MovesCompose i) → S.ConnectedNilpotent → ∀ (i₀ : I) (j₀ : Fin N) (R : S.AdditiveFamily i₀ j₀),
    ∃ (M : ℕ) (sh : List (((I × Bool) × Fin M) ⊕ Bool)), IsBalanced sh ∧
      (∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α →
        (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
        (∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y)) ∧
        (∃ s, S.evalShape R sh α s y ≠ y) ∧
        (∀ β s t, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) β →
          S.evalShape R sh α s (S.evalShape R sh β t y) = S.evalShape R sh β t (S.evalShape R sh α s y)) ∧
        ∀ i b s, S.MovePreservesIndex i → S.IsLegal y b →
          S.evalShape R sh α s (S.mv (i, true) b y) = S.mv (i, true) b (S.evalShape R sh α s y)) ∧
      ∀ (i : I) (y : Y) (c : Fin N → κ) (B : Set κ), S.IsLegal y c →
        (AlgebraicIndependent.matroid k κ).IsRkFinite B → (S.L (S.xi y) : Set κ) ⊆ B →
        range c ⊆ B →
        (∀ α, Desingularization.AbsorbingWords.IsGenericFamilyOver k B α → ∃ α', Desingularization.AbsorbingWords.IsGenericFamilyOver k B α' ∧ ∀ s y', S.xi y' = S.xi y →
          S.evalShape R sh α s (S.mv (i, true) c y') = S.mv (i, true) c (S.evalShape R sh α' s y')) ∧
        (∀ α', Desingularization.AbsorbingWords.IsGenericFamilyOver k B α' → ∃ α, Desingularization.AbsorbingWords.IsGenericFamilyOver k B α ∧ ∀ s y', S.xi y' = S.xi y →
          S.evalShape R sh α s (S.mv (i, true) c y') = S.mv (i, true) c (S.evalShape R sh α' s y'))

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]

def _root_.Desingularization.AbsorbingWords.GaussFamily.IsHenselianGenerated {E : Type*} [NormedField E] [Algebra k E] {v : AbsoluteValue K ℝ} {N : ℕ}
    (T : Desingularization.AbsorbingWords.GaussFamily k E v N) : Prop :=
  ∀ x : E, ‖x‖ ≤ 1 → ∃ (θ θ₀ : E) (G P₁ P₂ : Polynomial E),
    (∀ i, G.coeff i ∈ IntermediateField.adjoin k (range T.ι ∪ range T.a) ∧ ‖G.coeff i‖ ≤ 1) ∧
    (∀ i, P₁.coeff i ∈ IntermediateField.adjoin k (range T.ι ∪ range T.a) ∧ ‖P₁.coeff i‖ ≤ 1) ∧
    (∀ i, P₂.coeff i ∈ IntermediateField.adjoin k (range T.ι ∪ range T.a) ∧ ‖P₂.coeff i‖ ≤ 1) ∧
    θ₀ ∈ IntermediateField.adjoin k (range T.ι ∪ range T.a) ∧ ‖θ₀‖ ≤ 1 ∧ ‖θ - θ₀‖ < 1 ∧
    G.eval θ = 0 ∧ ‖G.derivative.eval θ‖ = 1 ∧ ‖P₂.eval θ‖ = 1 ∧ x = P₁.eval θ / P₂.eval θ

end

def ActionsEquivariantLipschitzComposable : Prop :=
  ∀ (k K κ : Type u) [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ] [IsAlgClosed κ]
    (v : Valuation K ℝ≥0),
    (∀ (e : ℕ) (ℓ : HenselianPointAction k v (Desingularization.AbsorbingWords.RealHahnSeries κ) e),
      (∀ (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ z, ‖g z‖ = ‖z‖) → ∀ P s, IsPointOverValuation v P →
        (∀ i, ‖s i‖ ≤ 1) → ℓ.act ((g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp P) (fun i => g (s i)) =
          (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (ℓ.act P s)) ∧
      ∀ (θ : ℝ) P Q s s', 0 ≤ θ → θ < 1 → IsPointOverValuation v P → (∀ f, ‖Q f - P f‖ ≤ θ * ‖P f‖) →
        (∀ i, ‖s i‖ ≤ 1) → (∀ i, ‖s' i - s i‖ ≤ θ) →
        ∀ f, ‖ℓ.act Q s' f - ℓ.act P s f‖ ≤ θ * ‖P f‖) ∧
    ∀ (e : ℕ) (ℓ ℓi : Fin e → HenselianPointAction k v (Desingularization.AbsorbingWords.RealHahnSeries κ) 1), (∀ i, PreservesSameGraded (ℓ i) ∧ PreservesSameGraded (ℓi i) ∧
      IsInverseAction (ℓ i) (ℓi i)) → ∃ Θ Θi : HenselianPointAction k v (Desingularization.AbsorbingWords.RealHahnSeries κ) e, PreservesSameGraded Θ ∧ PreservesSameGraded Θi ∧ IsInverseAction Θ Θi ∧
        ∀ P s, IsPointOverValuation v P → (∀ i, ‖s i‖ ≤ 1) →
          Θ.act P s = (List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P ∧
          Θi.act P s = (List.finRange e).foldl (fun Q i => (ℓi i).act Q ![s i]) P

end Desingularization.SemistableReduction.EquivariantActions
