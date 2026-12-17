import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartSubalgebra
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness

def ChartFittingIdealSmoothBaseChange : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A K B KB : Type u) [CommRing A] [CommRing K] [Algebra A K] [CommRing B]
    [CommRing KB] [Algebra B KB] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FiniteType k A] [IsReduced A] [IsLocalization (nonZeroDivisors A) K]
    [IsLocalization (nonZeroDivisors B) KB] [Algebra.Smooth A B] (l : ℕ),
    Module.Free B (KaehlerDifferential A B) → Module.finrank B (KaehlerDifferential A B) = l →
    ∀ (φK : K →+* KB), φK.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B) →
    ∀ (𝔠 IS : Ideal A) (Q : BigradedData A K) (QB : BigradedData B KB), IsReesData Q 𝔠 IS →
      IsReesData QB (𝔠.map (algebraMap A B)) (IS.map (algebraMap A B)) →
    ∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
      (h₁B : φK m₁ ∈ QB.piece (n + 1, 0)) (h₂B : φK m₂ ∈ QB.piece (0, n' + 1))
      (ψ : Q.Chart h₁ h₂ →+* QB.Chart h₁B h₂B),
      (∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (hxB : φK x ∈ QB.piece ν),
        ψ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx)) = algebraMap QB.bigradedAlgebra (QB.Chart h₁B h₂B) (QB.generator hxB)) →
      (∀ a : A, ψ (algebraMap A (Q.Chart h₁ h₂) a) = algebraMap B (QB.Chart h₁B h₂B) (algebraMap A B a)) →
      ∀ D : ℕ,
        Ideal.map ψ (Ideal.span {Q.chartParameter h₁ h₂} * chartFittingIdeal k Q h₁ h₂ D) =
          Ideal.span {QB.chartParameter h₁B h₂B} * chartFittingIdeal k QB h₁B h₂B (D + l)

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
