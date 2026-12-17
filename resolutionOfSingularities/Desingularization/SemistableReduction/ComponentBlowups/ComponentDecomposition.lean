import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModel
import Mathlib
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
import Desingularization.SemistableReduction.FunctionFieldModels.StalkRegularIntegrallyClosed
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedVarietySpace
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatedness
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParameters
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenter
import Desingularization.SemistableReduction.FunctionFieldModels.CenterOfTrivialGrading
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRing
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChart
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.SemistableReduction.LogChartAlgebra.DimensionFormula
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecialization
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphism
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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.RegularSncBlowups
universe u

def BlowupSigmaOfComponents : Prop := ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (m : ℕ) (q : Fin m → X.IdealSheafData)
  (a : X.IdealSheafData) (W : Fin m → Scheme.{u}) (π : ∀ i, W i ⟶ (q i).subscheme),
  (⨅ i, q i) = ⊥ → a = (⨆ i, (a ⊓ ⨅ (k : Fin m) (_ : k ≠ i), q k)) →
  (∀ i, Desingularization.Blowup.IsBlowupAlongIdealSheaf (π i) (a.comap (q i).subschemeι)) →
  Desingularization.Blowup.IsBlowupAlongIdealSheaf (Sigma.desc fun i => π i ≫ (q i).subschemeι) a

def ExtensionByZero : Prop := ∀ (X : Scheme.{u}) (m : ℕ) (q : Fin m → X.IdealSheafData)
  (b : ∀ i, (q i).subscheme.IdealSheafData),
  (∀ i, b i ≤ (⨅ (k : Fin m) (_ : k ≠ i), q k).comap (q i).subschemeι) →
  (∀ i, (⨆ j, ((b j).map (q j).subschemeι ⊓ ⨅ (k : Fin m) (_ : k ≠ j), q k)).comap (q i).subschemeι = b i) ∧
  (⨆ j, ((b j).map (q j).subschemeι ⊓ ⨅ (k : Fin m) (_ : k ≠ j), q k)) =
    ⨆ i, ((⨆ j, ((b j).map (q j).subschemeι ⊓ ⨅ (k : Fin m) (_ : k ≠ j), q k)) ⊓ ⨅ (k : Fin m) (_ : k ≠ i), q k)

def EffectiveCartierPullbackSplits : Prop := ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (m : ℕ) (q : Fin m → X.IdealSheafData)
  (a : X.IdealSheafData) (T : Scheme.{u}) (g : T ⟶ X),
  (⨅ i, q i) = ⊥ → a = (⨆ i, (a ⊓ ⨅ (k : Fin m) (_ : k ≠ i), q k)) → Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (a.comap g) →
  ∃ V : Fin m → T.Opens, (∀ t : T, ∃ i, t ∈ V i) ∧ (∀ i j, i ≠ j → Disjoint (V i) (V j)) ∧
    (∀ i, q i ≤ ((V i).ι ≫ g).ker) ∧ ∀ i (V' : T.Opens), q i ≤ (V'.ι ≫ g).ker → V' ≤ V i

end Desingularization.SemistableReduction.RegularSncBlowups
