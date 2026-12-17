import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RelativeDimension
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RelativeIntegralClosure
universe u

namespace Desingularization.FunctorialResolution.NormalizedBlowupCharts

open Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

def ratioSet {A : Type u} (K : Type u) [CommRing A] [CommRing K] [Algebra A K] (𝔞 : Ideal A) (f : A) : Set K :=
  {y | ∃ a ∈ 𝔞, y * algebraMap A K f = algebraMap A K a}

noncomputable abbrev normalizedBlowup {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (X G : Set K) (g : K) : Subalgebra A K :=
  relIntegralClosure (Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G))

noncomputable abbrev blowupChart {A : Type u} (K : Type u) [CommRing A] [CommRing K] [Algebra A K] {mc : ℕ} (cc : Fin mc → A)
    (i : Fin mc) : Subalgebra A K :=
  normalizedBlowup (Set.range (algebraMap A K)) (Set.range (algebraMap A K ∘ cc)) (algebraMap A K (cc i))

def ExistsChartGenerators : Prop :=
  ∀ (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K] [IsReduced A]
    [IsNoetherianRing A] (𝔞 IS : Ideal A) (ea eb : ℕ), 1 ≤ ea → 1 ≤ eb →
    (∃ x ∈ 𝔞, x ∈ nonZeroDivisors A) → (∃ x ∈ IS, x ∈ nonZeroDivisors A) →
    ∃ (mc : ℕ) (cc : Fin mc → A),
      Ideal.span (Set.range cc) = (𝔞 ^ ea * IS ^ eb) * ((𝔞 ^ ea * IS ^ eb) * IS) ∧
      (∀ i, cc i ∈ nonZeroDivisors A) ∧
      ∀ i, ∃ (f : A) (z : K), f ∈ 𝔞 ∧ f ∈ nonZeroDivisors A ∧
        (∀ a ∈ 𝔞, ∃ y ∈ blowupChart K cc i, y * algebraMap A K f = algebraMap A K a) ∧
        z ∈ Algebra.adjoin A (ratioSet K 𝔞 f) ∧
        (∀ j, algebraMap A K (cc j) * Ring.inverse (algebraMap A K (cc i)) * z ∈
          Algebra.adjoin A (ratioSet K 𝔞 f)) ∧
        ∃ M : ℕ, 1 ≤ M ∧ ∀ s ∈ IS, ∃ y ∈ blowupChart K cc i, y * z = algebraMap A K s ^ M

def ExistsRegularNormalizedChart : Prop :=
  ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] (𝔞 IS : Ideal A),
    NormalizedBlowupSmoothAway k (K := FractionRing A) 𝔞 IS → ∀ f ∈ 𝔞, f ∈ nonZeroDivisors A →
    ∃ R₀ : Subalgebra A (FractionRing A),
      ratioSet (FractionRing A) 𝔞 f ⊆ R₀ ∧
      (∀ x : FractionRing A, IsIntegral R₀ x → x ∈ R₀) ∧
      (∀ D : Subalgebra A (FractionRing A), ratioSet (FractionRing A) 𝔞 f ⊆ relIntegralClosure D → R₀ ≤ relIntegralClosure D) ∧
      ∀ (q : Ideal R₀) [q.IsPrime], ∀ g ∈ IS, algebraMap A R₀ g ∉ q →
        IsRegularLocalRing (Localization.AtPrime q)

end Desingularization.FunctorialResolution.NormalizedBlowupCharts
