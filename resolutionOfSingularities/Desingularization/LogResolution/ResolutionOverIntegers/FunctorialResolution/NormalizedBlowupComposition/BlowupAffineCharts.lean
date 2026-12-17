import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralOverIdeal
open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers

structure BlowupAffineCharts {S B : Scheme.{u}} (b : B ⟶ S) (K : S.IdealSheafData) (U : S.affineOpens) where
  Bc : Γ(S, U) → B.Opens
  le : ∀ a, Bc a ≤ b ⁻¹ᵁ (U : S.Opens)
  aff : ∀ a ∈ K.ideal U, IsAffineOpen (Bc a)
  cov : ∀ G : Set Γ(S, U), Ideal.span G = K.ideal U → ∀ x : B, x ∈ b ⁻¹ᵁ (U : S.Opens) →
    ∃ a ∈ G, x ∈ Bc a
  nzd : ∀ a ∈ K.ideal U, b.appLE U (Bc a) (le a) a ∈ nonZeroDivisors Γ(B, Bc a)
  dvd : ∀ a ∈ K.ideal U, ∀ k ∈ K.ideal U, ∃ t, b.appLE U (Bc a) (le a) a * t = b.appLE U (Bc a) (le a) k
  sub : ∀ a ∈ K.ideal U, ∀ y : Γ(B, Bc a), ∃ (n : ℕ) (r : Γ(S, U)), r ∈ K.ideal U ^ n ∧
    b.appLE U (Bc a) (le a) a ^ n * y = b.appLE U (Bc a) (le a) r
  bo : ∀ a ∈ K.ideal U, B.basicOpen (b.app U a) ≤ Bc a
  bo2 : ∀ a ∈ K.ideal U, ∀ a' ∈ K.ideal U, ∀ t : Γ(B, Bc a'),
    b.appLE U (Bc a') (le a') a' * t = b.appLE U (Bc a') (le a') a → B.basicOpen t ≤ Bc a

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers
