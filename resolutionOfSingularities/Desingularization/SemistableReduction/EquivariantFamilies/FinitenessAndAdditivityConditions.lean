import Desingularization.SemistableReduction.EquivariantFamilies.EquivariantSpecialization

open Set

namespace Desingularization.SemistableReduction.EquivariantActions
universe u v w x

def NonemptyRhoOfAdditive : Prop :=
  ∀ (k : Type u) (κ : Type v) (𝒜 Y Ξ : Type w) (I : Type x) [Field k] [Field κ] [Algebra k κ]
    [IsAlgClosed κ] [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] (N n : ℕ)
    (S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n), ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ →
    ∀ (i₀ : I) (j₀ : Fin N), S.MovePreservesIndex i₀ →
    (∀ y (a a' a'' : Fin N → κ), AlgebraicIndependent (S.L (S.xi y)) (Sum.elim a a') →
      S.IsLegal y a'' → a'' j₀ = a j₀ + a' j₀ →
      S.mv (i₀, true) a' (S.mv (i₀, true) a y) = S.mv (i₀, true) a'' y) →
    (∃ y a, S.IsLegal y a ∧ S.mv (i₀, true) a y ≠ y) → Nonempty (S.AdditiveFamily i₀ j₀)

end Desingularization.SemistableReduction.EquivariantActions
