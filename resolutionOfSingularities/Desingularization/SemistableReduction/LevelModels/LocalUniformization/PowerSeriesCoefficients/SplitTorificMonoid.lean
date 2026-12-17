import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TorificGoodChart
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

def IsSplitWithFreeConstants {k : Type u} [Field k] (vk : Valuation k NNReal) {Λ : Type} [AddCommGroup Λ] (Q' : Set (k × Λ)) (a₀ : k × Λ) : Prop :=
  ∃ (r f m : ℕ) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (t : Fin m → Fin r → kˣ) (κ : Fin f → kˣ), 0 < m ∧
    (∀ x : k × Λ, x ∈ Q' ↔ x.1 ≠ 0 ∧ (x.1 * ((∏ j, κ j ^ (ψ x.2).2 j : kˣ) : k), (ψ x.2).1) ∈ GlobalPrincipalization.polytopeMonoid vk t ∧
      ∀ j, 0 ≤ (ψ x.2).2 j) ∧
    (ψ a₀.2).2 = 0 ∧ a₀ ∈ Q' ∧ ∀ x ∈ Q', (ψ x.2).2 = 0 → ∃ n : ℕ, (a₀.1 ^ n / x.1, n • a₀.2 - x.2) ∈ Q'

def TorificMonoidFiniteAndSplitWithConstants {k : Type u} [Field k] (vk : Valuation k NNReal) : Prop := ∀ (r c M m : ℕ) (t : Fin m → Fin r → kˣ) (wt : ExponentLattice r c →+ ℤ) (q : ℤ)
    (m₁ : k × ExponentLattice r c), 0 < m → 0 < M → q * wt (0, 0, 1) = M → m₁ ∈ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk t) c → m₁.2.2.1 = 0 → wt m₁.2 = 1 →
  (∃ S : Finset (k × ExponentLattice r c), (∀ s ∈ S, s ∈ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk t) c ∧ wt s.2 = 0) ∧
    ∀ x ∈ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk t) c, wt x.2 = 0 → ∃ (e : k × ExponentLattice r c → ℕ) (u : k), vk u ≤ 1 ∧
      x.1 = u * ∏ s ∈ S, s.1 ^ e s ∧ x.2 = ∑ s ∈ S, e s • s.2) ∧
  (∀ l : ℤ, ∃ S : Set (k × ExponentLattice r c), S.Finite ∧ (∀ s ∈ S, s ∈ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk t) c ∧ wt s.2 = l) ∧
    ∀ x ∈ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk t) c, wt x.2 = l → ∃ s ∈ S, (x.1 / s.1, x.2 - s.2) ∈ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk t) c) ∧
  ∀ g : Fin M → k × ExponentLattice r c, (∀ l, g l ∈ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk t) c ∧ wt (g l).2 = (l : ℕ)) →
    (∀ a : k, (a, (0 : ExponentLattice r c)) ∈ torificChartMonoid vk (GlobalPrincipalization.polytopeMonoid vk t) wt g → vk a ≤ 1) →
    ∃ ϖ : k, ϖ ≠ 0 ∧ vk ϖ < 1 ∧ IsSplitWithFreeConstants vk (torificChartMonoid vk (GlobalPrincipalization.polytopeMonoid vk t) wt g) (ϖ, 0) ∧
      IsSplitWithFreeConstants vk {x : k × wt.ker | (x.1, (x.2 : ExponentLattice r c)) ∈ torificChartMonoid vk (GlobalPrincipalization.polytopeMonoid vk t) wt g} (ϖ, 0)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
