import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.MoveSystemFibers

open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
universe u v w x

def IsAbsorbingWord {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
    [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} (S : MoveSystem k κ 𝒜 Y Ξ I N n) (u : List (I × Bool)) :
    Prop :=
  ∀ (i : I) (y : Y) (c : Fin N → κ) (B : Set κ), S.IsLegal y c →
    (AlgebraicIndependent.matroid k κ).IsRkFinite B → (S.L (S.xi y) : Set κ) ⊆ B → range c ⊆ B →
    (∀ a, IsGenericBlock k B a → ∃ a', IsGenericBlock k B a' ∧
      ∀ y', S.xi y' = S.xi y → S.evalWord u a y' = S.evalWord u a' (S.mv (i, true) c y')) ∧
    (∀ a', IsGenericBlock k B a' → ∃ a, IsGenericBlock k B a ∧
      ∀ y', S.xi y' = S.xi y → S.evalWord u a y' = S.evalWord u a' (S.mv (i, true) c y'))

def ExistsAbsorbingWord : Prop :=
  ∀ (k : Type u) (κ : Type v) (𝒜 Y Ξ : Type w) (I : Type x) [Field k] [Field κ] [Algebra k κ]
    [IsAlgClosed κ] [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] (N n : ℕ)
    (S : MoveSystem k κ 𝒜 Y Ξ I N n), ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ →
    (∀ i, S.HasComposableMoves i) → ∃ u : List (I × Bool), IsAbsorbingWord S u

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
