import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationIdealConditions
import Desingularization.SemistableReduction.SncBlowups.NormalizedBlowupChart
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels Desingularization.RegularLocalRings
universe u

namespace IntegralClosureBlowup
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_normalization (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := fun z hz =>
  Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.2 (isIntegral_algebraMap (R := A) (x := (⟨z, hz⟩ : A)))

theorem normalization_le {A R : Subalgebra k K} (h : A ≤ R) (hR : ∀ z : K, IsIntegral R z → z ∈ R) :
    Desingularization.LogRegularModels.normalization A ≤ R := fun z hz => hR z (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.isIntegral_of_le h (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.1 hz))

end IntegralClosureBlowup

namespace IntegralClosureBlowup
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X₀ : Scheme.{u}} [IsIntegral X₀] (M₀ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel X₀ k K)

structure GeneratorChart (J : Desingularization.LogRegularModels.IdealSheaf k K) (I₀ : X₀.IdealSheafData) where
  U : X₀.affineOpens
  hη : genericPoint X₀ ∈ (U : X₀.Opens)
  c : Set K
  S : Set K
  s₀ : ℕ
  d₀ : ℕ
  cfin : c.Finite
  csub : c ⊆ Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra M₀ U hη
  cgen : ∀ x ∈ (U : X₀.Opens), M₀.idealOfIdealSheaf I₀ (M₀.stalkSubalgebra x) = Desingularization.LogRegularModels.spanIn (M₀.stalkSubalgebra x) c
  cne : ∃ g ∈ c, g ≠ 0
  Sfin : S.Finite
  Ssub : S ⊆ Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra M₀ U hη)
  Sgen : ∀ R ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra M₀ U hη)), J R = Desingularization.LogRegularModels.spanIn R S
  cond : ∀ s ≥ s₀, ∀ x ∈ ((Submodule.span (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra M₀ U hη) c ^ s : Submodule (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra M₀ U hη) K) : Set K),
    ∀ h ∈ Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra M₀ U hη), x * h ∈ Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra M₀ U hη
  npow : ∀ d ≥ d₀, ∀ a ∈ S, a ≠ 0 → Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra M₀ U hη)) S a =
    Algebra.adjoin k ((Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra M₀ U hη) : Set K) ∪
      (fun f => f / a ^ d) '' Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.integralClosurePowSpan (Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra M₀ U hη)) S d)

end IntegralClosureBlowup

end Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups
