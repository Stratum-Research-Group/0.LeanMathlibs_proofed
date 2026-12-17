import Desingularization.LogResolution.NormalizedBlowupResolution.NormalizedBlowupResolution
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms
import Desingularization.LogResolution.PresentationChains.BallPresentationsTorification
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.SingleBlowupResolution
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.SchemeModels Desingularization.RegularLocalRings
universe u

namespace NormalizedBlowupCharts
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X₀ : Scheme.{u}} [IsIntegral X₀] (M₀ : Desingularization.LogResolution.SchemeModels.FunctionFieldModel X₀ k K)

structure AffineChart (J : Desingularization.LogRegularModels.IdealSheaf k K) (I₀ : X₀.IdealSheafData) where
  U : X₀.affineOpens
  hη : genericPoint X₀ ∈ (U : X₀.Opens)
  c : Set K
  S : Set K
  s₀ : ℕ
  d₀ : ℕ
  cfin : c.Finite
  csub : c ⊆ Desingularization.LogResolution.SchemeModels.SectionsInFunctionField.sectionsImage M₀ U hη
  cgen : ∀ x ∈ (U : X₀.Opens), M₀.idealOfIdealSheaf I₀ (M₀.stalkImage x) = Desingularization.LogRegularModels.spanIn (M₀.stalkImage x) c
  cne : ∃ g ∈ c, g ≠ 0
  Sfin : S.Finite
  Ssub : S ⊆ Desingularization.LogRegularModels.normalization (Desingularization.LogResolution.SchemeModels.SectionsInFunctionField.sectionsImage M₀ U hη)
  Sgen : ∀ R ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Desingularization.LogResolution.SchemeModels.SectionsInFunctionField.sectionsImage M₀ U hη)), J R = Desingularization.LogRegularModels.spanIn R S
  cond : ∀ s ≥ s₀, ∀ x ∈ ((Submodule.span (Desingularization.LogResolution.SchemeModels.SectionsInFunctionField.sectionsImage M₀ U hη) c ^ s : Submodule (Desingularization.LogResolution.SchemeModels.SectionsInFunctionField.sectionsImage M₀ U hη) K) : Set K),
    ∀ h ∈ Desingularization.LogRegularModels.normalization (Desingularization.LogResolution.SchemeModels.SectionsInFunctionField.sectionsImage M₀ U hη), x * h ∈ Desingularization.LogResolution.SchemeModels.SectionsInFunctionField.sectionsImage M₀ U hη
  npow : ∀ d ≥ d₀, ∀ a ∈ S, a ≠ 0 → Desingularization.LogResolution.BirationalAlgebra.normalizedBlowupChart (Desingularization.LogRegularModels.normalization (Desingularization.LogResolution.SchemeModels.SectionsInFunctionField.sectionsImage M₀ U hη)) S a =
    Algebra.adjoin k ((Desingularization.LogRegularModels.normalization (Desingularization.LogResolution.SchemeModels.SectionsInFunctionField.sectionsImage M₀ U hη) : Set K) ∪
      (fun f => f / a ^ d) '' Desingularization.LogResolution.SingleBlowupResolution.integralClosureSpanPow (Desingularization.LogRegularModels.normalization (Desingularization.LogResolution.SchemeModels.SectionsInFunctionField.sectionsImage M₀ U hη)) S d)

end NormalizedBlowupCharts

end Desingularization.LogResolution.SingleBlowupResolution
