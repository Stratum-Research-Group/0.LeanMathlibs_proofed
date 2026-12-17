import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.RecenteredToricChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricChartCriterion
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension KaehlerDifferential

universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def ExistsAwayOmegaSpanned : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (π : IdealSheaf Λ K) (A : Subalgebra Λ K) (P : Ideal A) [P.IsPrime]
    (Sg : Set K) {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ) (y : Fin c → K) (T : Set K),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → Sg.Finite → IsGeneratedOn A π Sg → ∀ hα : IsInterior Q α,
    ∀ (hQA : ∀ q ∈ Q, unitMonomial e q ∈ A) (hyA : ∀ i, y i ∈ A),
    π (localizationAt A P) = spanIn (localizationAt A P) {unitMonomial e α} → unitMonomial e α ∈ nonUnitsIn (localizationAt A P) → (p : K) ∈ π (localizationAt A P) →
    (∀ i, algebraMap Λ K (t i) ∈ π (localizationAt A P)) →
    (∀ ω : Ω[(A ⧸ Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A)})⁄ℤ], ∃ g : A, g ∉ P ∧
      Ideal.Quotient.mk (Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A)}) g • ω ∈
        Submodule.span (A ⧸ Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A)})
          ({ω' | ∃ (q : Fin r → ℤ) (hq : q ∈ Q), ω' = KaehlerDifferential.D ℤ (A ⧸ Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A)})
              (Ideal.Quotient.mk _ ⟨unitMonomial e q, hQA q hq⟩)} ∪
            Set.range fun j => KaehlerDifferential.D ℤ (A ⧸ Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A)})
              (Ideal.Quotient.mk _ ⟨y j, hyA j⟩))) →
    T.Finite → T ⊆ localizationAt A P →
    ∃ s ∈ A, IsUnitIn (localizationAt A P) s ∧ T ⊆ away A s ∧
      (∀ R' ∈ spec (away A s), π R' = spanIn R' {unitMonomial e α} ∧ (p : K) ∈ π R' ∧ ∀ i, algebraMap Λ K (t i) ∈ π R') ∧
      ∃ (hQs : ∀ q ∈ Q, unitMonomial e q ∈ away A s) (hys : ∀ i, y i ∈ away A s),
        ∀ ω : Ω[(away A s ⧸ Ideal.span {(⟨unitMonomial e α, hQs α hα.1⟩ : away A s)})⁄ℤ],
          ω ∈ Submodule.span (away A s ⧸ Ideal.span {(⟨unitMonomial e α, hQs α hα.1⟩ : away A s)})
            (D ℤ (away A s ⧸ Ideal.span {(⟨unitMonomial e α, hQs α hα.1⟩ : away A s)}) ''
              (Ideal.Quotient.mk (Ideal.span {(⟨unitMonomial e α, hQs α hα.1⟩ : away A s)}) '' monomialParameterSet (away A s) Q e y))

end ToricChartCriterion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
