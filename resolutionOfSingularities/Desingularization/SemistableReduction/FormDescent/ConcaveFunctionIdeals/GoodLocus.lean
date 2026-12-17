import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.VerticalBaseChangePoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ToricStrata
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.MonomialPullback
import Desingularization.SemistableReduction.LevelModels.RationalCones.LatticeForms
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.OpennessOfLogCoordinates
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ToricVerticalPoints.VerticalLocalToric
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.DiscreteLevelProperties
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem uniformizerForm_mem_valuationIntegerSubalgebra (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) : L.uniformizerForm ∈ S :=
  S.algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer)

theorem uniformizerForm_ne_zero (L : FunctionFieldForm g K) : L.uniformizerForm ≠ 0 := fun e => by
  have h := congrArg L.incl e
  rw [inclusion_uniformizerForm_eq_algebraMap, map_zero] at h
  exact L.ne ((map_eq_zero _).1 h)

def goodLocus {L : FunctionFieldForm g K} {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L V) : ModelSpace L.valuation L.FormField := s.𝒳

theorem hasLogCoordinates_restrictSubalgebra (hDn : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordDescends.{u}) (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K)
    (hF : IsFunctionField g K) (hv : IsVertical g R) (hP : IsPointDefinedOverForm L R) (hG : HasLogCoordOfLevel L R) : HasLogCoordinates L.uniformizerIdeal (L.restrictSubalgebra R) := by
  obtain ⟨C, h1, h2, h3, h4⟩ := hG
  obtain ⟨C', -⟩ := hDn p kk g K L R hF hv hP C h1 h2 h3 h4
  exact ⟨C'⟩

theorem uniformizerForm_mem_nonunitsIn_of_isVertical (L : FunctionFieldForm g K) (R : Subalgebra L.valuation.integer L.FormField) (hR : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.IsVertical R) : L.uniformizerForm ∈ nonunitsIn R := by
  obtain ⟨a, ha0, ha1, haR, hau⟩ := hR
  refine ⟨uniformizerForm_mem_valuationIntegerSubalgebra L R, fun hu => hau ⟨haR, (map_ne_zero _).2 ha0, ?_⟩⟩
  have hva : 0 < L.valuation a := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ha0)
  have hlt : L.valuation L.subfieldUniformizer < 1 := L.lt
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hva hlt
  have hb : L.valuation (L.subfieldUniformizer ^ N / a) ≤ 1 := by
    rw [map_div₀, map_pow]; exact (div_le_one hva).2 hN.le
  have hp0 : L.uniformizerForm ≠ 0 := uniformizerForm_ne_zero L
  have e : (algebraMap L.E L.FormField a)⁻¹ = algebraMap L.valuation.integer L.FormField ⟨L.subfieldUniformizer ^ N / a, hb⟩ * (L.uniformizerForm⁻¹) ^ N := by
    change _ = algebraMap L.E L.FormField (L.subfieldUniformizer ^ N / a) * _
    have ha' : algebraMap L.E L.FormField a ≠ 0 := (map_ne_zero _).2 ha0
    rw [map_div₀, map_pow, inv_pow]
    change _ = L.uniformizerForm ^ N / _ * _
    field_simp
  rw [e]; exact R.mul_mem (R.algebraMap_mem _) (R.pow_mem hu.2.2 N)

theorem goodLocus_isGoodAtVerticalPoints_and_radical_eq (hDn : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordDescends.{u}) (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (hLevelPropertiesOfDiscrete : LevelPropertiesOfDiscrete g) (L : FunctionFieldForm g K)
    (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : FormModel L V) (hs : s.VerticalPointsBijective)
    (hF : IsFunctionField g K) (hGL : ∀ R ∈ V, IsVertical g R → HasLogCoordOfLevel L R) (_hne : ∃ R ∈ V, IsVertical g R) :
    (∀ S ∈ s.𝒳, L.uniformizerForm ∈ nonunitsIn S → S ∈ goodLocus s) ∧ Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.IsGoodAtVerticalPoints (goodLocus s) L.uniformizerIdeal (goodLocus s) ∧
    (∀ R ∈ goodLocus s, radical R (pullback (goodLocus s) L.uniformizerIdeal R) = radical R {L.uniformizerForm}) ∧
    (∀ R ∈ goodLocus s, L.uniformizerForm ∈ monomials (pullback (goodLocus s) L.uniformizerIdeal) R) := by
  have hI := hLevelPropertiesOfDiscrete.idealSheafProperties L.toDiscreteSubfieldOver
  have hvar : IsSeparatedVariety (goodLocus s) := s.var
  have hidl : IsCoherentIdealSheaf (goodLocus s) L.uniformizerIdeal := by
    intro A _ hAV
    have hpA : L.uniformizerForm ∈ A := uniformizerForm_mem_valuationIntegerSubalgebra L A
    exact ⟨{L.uniformizerForm}, Set.finite_singleton _, Set.singleton_subset_iff.2 hpA, ⟨_, rfl, uniformizerForm_ne_zero L⟩, fun _ _ => rfl⟩
  have hpull : ∀ R ∈ goodLocus s, pullback (goodLocus s) L.uniformizerIdeal R = L.uniformizerIdeal R := fun R hR => hI.pull_self hvar hidl hR
  have hrad : ∀ R ∈ goodLocus s, radical R (pullback (goodLocus s) L.uniformizerIdeal R) = radical R {L.uniformizerForm} := fun R hR => by
    rw [hpull R hR]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.radical_span R {L.uniformizerForm}
  refine ⟨fun S hS _ => hS, ⟨hvar, hidl, hvar, fun R hR => ⟨R, hR, le_rfl, fun _ h => h⟩, fun R hR hVt => ?_,
    L.subfieldUniformizer, fun h => L.ne (congrArg Subtype.val h), L.lt, hrad⟩, hrad, fun R hR => ?_⟩
  · obtain ⟨R0, hR0, hv, rfl⟩ := hs.2 R hR (uniformizerForm_mem_nonunitsIn_of_isVertical L R hVt)
    unfold HasLogCoordinates; rw [hpull _ hR]; exact hasLogCoordinates_restrictSubalgebra hDn p L R0 hF hv (hs.1 R0 hR0 hv) (hGL R0 hR0 hv)
  · refine ⟨uniformizerForm_mem_valuationIntegerSubalgebra L R, uniformizerForm_ne_zero L, ?_⟩
    rw [hpull R hR]
    intro z hz
    refine ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.span_subset_of_subset R (Set.singleton_subset_iff.2 (uniformizerForm_mem_valuationIntegerSubalgebra L R)) hz, 1, ?_⟩
    rw [pow_one]; exact hz
end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
