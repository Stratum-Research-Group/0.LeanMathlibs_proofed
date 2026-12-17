import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.EquivariantVarietiesWithBoundary
noncomputable section
open scoped BigOperators Classical
namespace Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

def GeneratedByIntegralConstantsAnd {k : Type u} [Field k] (vk : Valuation k NNReal) {r : ℕ} (S : Finset (k × (Fin r → ℤ))) (q : k × (Fin r → ℤ)) : Prop :=
  ∃ (n : k × (Fin r → ℤ) → ℕ) (c : k), vk c ≤ 1 ∧ q.1 = c * ∏ s ∈ S, s.1 ^ n s ∧ q.2 = ∑ s ∈ S, n s • s.2

def PolytopeMonoidFinitelyGenerated : Prop := ∀ (k : Type u) [Field k] (vk : Valuation k NNReal) [DiscretelyValuedBaseSubfield vk] (r m : ℕ) (t : Fin m → Fin r → kˣ), 0 < m →
  ∃ S : Finset (k × (Fin r → ℤ)), (∀ s ∈ S, s ∈ polytopeMonoid vk t ∧ s.1 ≠ 0) ∧ ∀ q ∈ polytopeMonoid vk t, GeneratedByIntegralConstantsAnd vk S q

def SaturationOfGeneratorsIsPolytopeMonoid : Prop := ∀ (k : Type u) [Field k] [IsAlgClosed k] (vk : Valuation k NNReal) [DiscretelyValuedBaseSubfield vk] (r m : ℕ) (t : Fin m → Fin r → kˣ)
    (S S' : Finset (k × (Fin r → ℤ))), 0 < m → (∀ s ∈ S, s ∈ polytopeMonoid vk t ∧ s.1 ≠ 0) → (∀ q ∈ polytopeMonoid vk t, GeneratedByIntegralConstantsAnd vk S q) → (∀ s ∈ S', s.1 ≠ 0) →
  (∀ c : k, GeneratedByIntegralConstantsAnd vk (S ∪ S') (c, 0) → vk c ≤ 1) →
  ∃ (m' : ℕ) (t' : Fin m' → Fin r → kˣ), 0 < m' ∧
    ∀ q : k × (Fin r → ℤ), q ∈ polytopeMonoid vk t' ↔ ∃ n : ℕ, 0 < n ∧ GeneratedByIntegralConstantsAnd vk (S ∪ S') (q.1 ^ n, n • q.2)

def IsPolytopeMonoidFace {k : Type u} [Field k] (vk : Valuation k NNReal) {r m : ℕ} (t : Fin m → Fin r → kˣ) (F : Set (k × (Fin r → ℤ))) : Prop :=
  F ⊆ {q | q ∈ polytopeMonoid vk t ∧ q.1 ≠ 0} ∧ ((1 : k), (0 : Fin r → ℤ)) ∈ F ∧
  (∀ q ∈ polytopeMonoid vk t, ∀ q' ∈ polytopeMonoid vk t, q.1 ≠ 0 → q'.1 ≠ 0 → (((q.1 * q'.1, q.2 + q'.2) : k × (Fin r → ℤ)) ∈ F ↔ q ∈ F ∧ q' ∈ F)) ∧
  ∀ c : k, (c, (0 : Fin r → ℤ)) ∈ F → vk c = 1

def FaceCutOutByVertices : Prop := ∀ (k : Type u) [Field k] (vk : Valuation k NNReal) [DiscretelyValuedBaseSubfield vk] (r m : ℕ) (t : Fin m → Fin r → kˣ) (F : Set (k × (Fin r → ℤ))),
  0 < m → IsPolytopeMonoidFace vk t F →
  ∃ I : Finset (Fin m), I.Nonempty ∧
    (∀ q ∈ polytopeMonoid vk t, q.1 ≠ 0 → (q ∈ F ↔ ∀ s ∈ I, vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k)) = 1)) ∧
    ∀ q : k × (Fin r → ℤ), (∀ s ∈ I, vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k)) ≤ 1) ↔
      ∃ f ∈ F, ((q.1 * f.1, q.2 + f.2) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk t

end Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
