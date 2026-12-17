import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDomination
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModel
import Mathlib
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
import Desingularization.SemistableReduction.FunctionFieldModels.StalkRegularIntegrallyClosed
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedVarietySpace
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatedness
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalization
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParameters
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenter
import Desingularization.SemistableReduction.FunctionFieldModels.CenterOfTrivialGrading
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
import Desingularization.SemistableReduction.FamilyLocalUniformization.FunctionFieldModels.StalkSubalgebraLocalRing
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChart
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.SemistableReduction.LogChartAlgebra.DimensionFormula
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.FamilyLocalUniformization.FunctionFieldModels.StalkSubalgebraSpecialization
import Desingularization.SemistableReduction.FamilyLocalUniformization.FunctionFieldModels.SpecSubalgebraMorphism
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDomination
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModel
import Desingularization.SemistableReduction.FunctionFieldModels.IsoOfAffineOpens
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels Desingularization.RegularLocalRings
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def integralClosurePowSpan (A : Subalgebra k K) (S : Set K) (d : ℕ) : Set K :=
  Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K)

def powSpanMulIntegralClosure (O A : Subalgebra k K) (c S : Set K) (s d : ℕ) : Set K :=
  {f | ∃ x ∈ ((Submodule.span O c ^ s : Submodule O K) : Set K), ∃ h ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.integralClosurePowSpan A S d, f = x * h}
end

variable (k : Type u) [Field k]

def SpecBlowupChartMemNormalizedChart : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (O A T : Subalgebra k K) (S c : Set K) (j : K)
  (d s : ℕ), O ≤ A → S.Finite → S ⊆ A → 0 < d → c ⊆ O →
  (∀ a ∈ S, a ≠ 0 → Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S a = Algebra.adjoin k ((A : Set K) ∪ (fun f => f / a ^ d) '' Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.integralClosurePowSpan A S d)) →
  (∀ f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.powSpanMulIntegralClosure O A c S s d, f ∈ O) →
  (∀ a ∈ S, a ≠ 0 → ∀ T' ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S a), ∃ g ∈ c, g ≠ 0 ∧ Desingularization.LogRegularModels.spanIn T' c = Desingularization.LogRegularModels.spanIn T' {g}) →
  j ∈ Desingularization.LogRegularModels.spanIn O (Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.powSpanMulIntegralClosure O A c S s d) → j ≠ 0 →
  T ∈ Desingularization.LogRegularModels.spec (Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' Desingularization.LogRegularModels.spanIn O (Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.powSpanMulIntegralClosure O A c S s d))) →
  ∃ a ∈ S, a ≠ 0 ∧ T ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S a)

def BlowupChartLocalToGlobal : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (O R T : Subalgebra k K) (E : Set K) (j : K),
  R ∈ Desingularization.LogRegularModels.spec O → E ⊆ O → j ∈ Desingularization.LogRegularModels.spanIn R E → j ≠ 0 →
  T ∈ Desingularization.LogRegularModels.spec (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' Desingularization.LogRegularModels.spanIn R E)) →
  ∃ j' ∈ Desingularization.LogRegularModels.spanIn O E, j' ≠ 0 ∧ T ∈ Desingularization.LogRegularModels.spec (Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j') '' Desingularization.LogRegularModels.spanIn O E))

def PowMulIntegralClosurePowEqSpan : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (O A R' : Subalgebra k K) (c S : Set K) (s d : ℕ)
  (I J : Desingularization.LogRegularModels.IdealSheaf k K), O ≤ A → R' ∈ Desingularization.LogRegularModels.spec A → c ⊆ O → S ⊆ A →
  I R' = Desingularization.LogRegularModels.spanIn R' c → J R' = Desingularization.LogRegularModels.spanIn R' S →
  Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal I s) (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal J d)) R' = Desingularization.LogRegularModels.spanIn R' (Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.powSpanMulIntegralClosure O A c S s d)

end Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups
