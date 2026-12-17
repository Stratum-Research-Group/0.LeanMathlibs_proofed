import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.StrictNormalCrossingsCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.TraceLocalData
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap IsLocalRing

universe u

noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceSnc

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def ResidueParametersGenerate : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)
    [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (d : TraceLocalData h), (1 : K) ∉ pullback h.F.X h.F.π d.R → d.residuePoint ∈ h.FH.X →
    (∀ k, d.residueOtherBoundaryEquation k ≠ 0) ∧ nonUnitsIn d.residuePoint = spanIn d.residuePoint (Set.range d.residueOtherBoundaryEquation ∪ Set.range d.residueParameter) ∧
      ringKrullDim d.residuePoint = ((d.C.r - 1 + d.C.c : ℕ) : WithBot ℕ∞)

def TraceComponentIsLocalization : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)
    [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (d : TraceLocalData h), (1 : K) ∉ pullback h.F.X h.F.π d.R → d.residuePoint ∈ h.FH.X →
    ∀ j (T : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH), T ∈ traceDivisors h.F h.D h.O h.ρ j → d.residuePoint ≤ T →
      ∃ O' ∈ h.D j.succ, O' ≠ h.O ∧ d.R ≤ O' ∧ T = localizationAt d.residuePoint (d.tracePrime O')

def RadicalBoundaryEqRadicalProd : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)
    [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (d : TraceLocalData h), (1 : K) ∉ pullback h.F.X h.F.π d.R → d.residuePoint ∈ h.FH.X →
    pullback h.FH.X h.FH.π d.residuePoint = spanIn d.residuePoint {d.residueBoundaryGenerator} →
    radicalIn d.residuePoint (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.FH.X h.FH.π) (traceDivisors h.F h.D h.O h.ρ) d.residuePoint) = radicalIn d.residuePoint {∏ k, d.residueOtherBoundaryEquation k}

variable {p}

theorem isSncWithDivisors_traceDivisors_residuePoint (h1 : ResidueParametersGenerate.{u} p) (h2 : TraceComponentIsLocalization.{u} p) (h3 : RadicalBoundaryEqRadicalProd.{u} p) {K : Type u} [Field K]
    [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] {h : ComponentSetting p K} [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (d : TraceLocalData h)
    (hZ : (1 : K) ∉ pullback h.F.X h.F.π d.R) (hSX : d.residuePoint ∈ h.FH.X) (hgen : pullback h.FH.X h.FH.π d.residuePoint = spanIn d.residuePoint {d.residueBoundaryGenerator}) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback h.FH.X h.FH.π) (traceDivisors h.F h.D h.O h.ρ) d.residuePoint := by
  obtain ⟨A, hA, hSA, -⟩ := exists_isNormalAffineChart_of_mem h.FH.var hSX
  obtain ⟨h0, hmax, hdim⟩ := h1 K h d hZ hSX
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SncGenerators.isSncAt_of_span_eq_nonUnitsIn ⟨A, hA, hSA⟩ d.residueOtherBoundaryEquation d.residueParameter (fun k => d.residueBoundaryEquation_mem _) d.residueParameter_mem h0 hmax hdim
    (h3 K h d hZ hSX hgen), ?_⟩
  rintro j T1 ⟨hT1, hS1⟩ T2 ⟨hT2, hS2⟩
  obtain ⟨O1, hO1, -, hR1, e1⟩ := h2 K h d hZ hSX j T1 hT1 hS1
  obtain ⟨O2, hO2, -, hR2, e2⟩ := h2 K h d hZ hSX j T2 hT2 hS2
  have e := d.hsub j.succ ⟨hO1, hR1⟩ ⟨hO2, hR2⟩
  rw [e1, e2, e]

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceSnc

end
