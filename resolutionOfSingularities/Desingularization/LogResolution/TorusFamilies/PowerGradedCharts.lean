import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.LocalizedFrames.LogBlowupWallIdeals
import Desingularization.LogResolution.TorusFamilies.PowerSeriesDeformations
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms
import Desingularization.LogResolution.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.PresentationChains.BallPresentationsTorification
open scoped BigOperators
namespace Desingularization.LogResolution.Torification
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Patching.ResolutionConditions Desingularization.LogResolution.FrameTowers
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def HasPowerWeight (i : K →ₐ[k] K') (μ : K') (l : ℤ) (f : K') : Prop := ∃ g, f = i g * μ ^ l

def IsPowerHomogeneous (i : K →ₐ[k] K') (μ : K') (f : K') : Prop := ∃ l, HasPowerWeight i μ l f

def IsPowerInvariant (i : K →ₐ[k] K') (μ : K') (A : Subalgebra k K') : Prop :=
  ∀ f ∈ A, f ∈ Submodule.span k {g | g ∈ A ∧ IsPowerHomogeneous i μ g}
end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def GradedLocalChart : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (μ : K')
  (E : Subalgebra k K') (M : ℕ) (c : K),
  Transcendental i.fieldRange μ → IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤ → 0 < M →
  Desingularization.LogRegularModels.IsAffineChart E → IsPowerInvariant i μ E → Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c) →
  Desingularization.LogRegularModels.IsAffineChart (E.comap i) ∧
  (∀ l : ℤ, ∃ S : Set K', S.Finite ∧ S ⊆ E ∧ (∀ f ∈ S, HasPowerWeight i μ l f) ∧
    ∀ R' ∈ Desingularization.LogRegularModels.spec E, Desingularization.LogRegularModels.spanIn R' {f | f ∈ R' ∧ HasPowerWeight i μ l f} = Desingularization.LogRegularModels.spanIn R' S) ∧
  (∀ R' ∈ Desingularization.LogRegularModels.spec E, R'.comap i ∈ Desingularization.LogRegularModels.spec (E.comap i)) ∧
  ∀ C : Subalgebra k K,
    (Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (C : Set K) ∪ {μ ^ M * i c, (μ ^ M * i c)⁻¹}))).comap i = Desingularization.LogRegularModels.normalization C
end Desingularization.LogResolution.Torification
