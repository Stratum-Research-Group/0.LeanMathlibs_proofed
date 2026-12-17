import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.BaseRingProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} {κ k K : Type u} [Field κ] [CommRing k]
  [Field K] [Algebra k K]

def LogLiftChart.IsLocalizationAway {sd : DoubleChartSide p C κ k K} {Rs : Subalgebra k K} (sc sc₁ : LogLiftChart sd Rs) : Prop :=
  ∃ f : sc.A', (∃ h : (f : K) ∈ sc₁.A', IsUnit (⟨f, h⟩ : sc₁.A')) ∧ ∀ a ∈ sc₁.A', ∃ m : ℕ, a * (f : K) ^ m ∈ sc.A'

def HasUnitAwayRefinement (sd : DoubleChartSide p C κ k K) : Prop :=
  ∀ (Rs : Subalgebra k K) (sc : LogLiftChart sd Rs) (s : sc.S'), s ∉ sc.z →
    ∃ (sc₁ : LogLiftChart sd Rs) (θ : sc.S' →+* sc₁.S'), IsUnit (θ s) ∧ sc.IsCompletedLocalizationOf sc₁ θ ∧ sc₁.f₀ = sc.f₀ ∧ sc.IsLocalizationAway sc₁

def LogLiftChart.IsLocalizedBlowupChart {sd : DoubleChartSide p C κ k K} {Rs : Subalgebra k K} (sc : LogLiftChart sd Rs) : Prop :=
  ∀ a : sc.A', ∃ u : sc.A', IsUnit (sc.familyProperties.ι u) ∧ (u : K) ∈ normalizedBlowupChart sd.R (sd.T : Set K) sc.f₀ ∧
    (u : K) * a ∈ normalizedBlowupChart sd.R (sd.T : Set K) sc.f₀

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
