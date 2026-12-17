import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SharpQuotientKrullDim
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricChartCriterion
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension KaehlerDifferential

universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def ToricChartOfRecentredChart : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (A' : Subalgebra Λ K) (P : Ideal A') [P.IsPrime]
    {r c rb f : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ) (y : Fin c → K)
    (pb : (Fin r → ℤ) →+ (Fin rb → ℤ)) (σ : (Fin rb → ℤ) →+ (Fin r → ℤ)) (γ : (Fin r → ℤ) →+ (Fin f → ℤ))
    (g : Fin f → (Fin r → ℤ)),
    ¬ IsUnit (p : Λ) → A'.FG → IsToric Q → ∀ hα : IsInterior Q α,
    ∀ (hQA : ∀ q ∈ Q, unitMonomial e q ∈ A') (_hyA : ∀ j, y j ∈ A'),
    rb + f = r → (∀ a, pb (σ a) = a) → (∀ x, x = σ (pb x) + ∑ i, γ x i • g i) →
    Function.Bijective (fun x => (pb x, γ x)) →
    (∀ x, pb x = 0 → ∃ a ∈ Q, ∃ b ∈ Q, pb a = 0 ∧ pb b = 0 ∧ x = a - b) →
    (∀ i, unitMonomial e (g i) ∈ A' ∧ (unitMonomial e (g i))⁻¹ ∈ A') →
    unitMonomial e α ∈ nonUnitsIn (localizationAt A' P) → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p (localizationAt A' P) (r + c) →
    (∀ ω : Ω[(A' ⧸ Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A')})⁄ℤ],
      ω ∈ Submodule.span (A' ⧸ Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A')})
        (D ℤ (A' ⧸ Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A')}) ''
          (Ideal.Quotient.mk (Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A')}) '' monomialParameterSet A' Q e y))) →
    SubalgebraToricChart p A' (Q.map pb) (recentredUnits e σ) (pb α) →
    ∃ T : SubalgebraToricChart p A' Q e α, ∀ i, ∃ j, T.y j = y i

end ToricChartCriterion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
