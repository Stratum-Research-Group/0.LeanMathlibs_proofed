import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.PolytopeMonoidRestriction
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.TranscendenceDegreeFormField
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.UniformizerForm
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdealCoherence
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ResidueTranscendenceBasisDescent
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinatesOfLevel
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescentOfSplitting
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateAscent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.ConcaveFunctionIdeal
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem subfield_mono {L L' : FunctionFieldForm g K} (h : L ≤ L') : L.E ≤ L'.E :=
  (show (L.E, L.incl.fieldRange) ≤ (L'.E, L'.incl.fieldRange) from h).1

theorem hasLogCoordOfLevel_mono {L L' : FunctionFieldForm g K} (h : L ≤ L') {R : Subalgebra g.vE.integer K} (hG : HasLogCoordOfLevel L R) : HasLogCoordOfLevel L' R := by
  obtain ⟨C, h1, h2, h3, h4⟩ := hG
  exact ⟨C, fun a => mem_range_inclusion_mono h (h1 a), fun a => mem_range_inclusion_mono h (h2 a), fun a => mem_range_inclusion_mono h (h3 a),
    fun s a => subfield_mono h (h4 s a)⟩

theorem exists_le_forall_mem_range_inclusion (hDir : FieldFormsDirected.{u}) (L : FunctionFieldForm g K) (T : Finset K) : ∃ L' : FunctionFieldForm g K, L ≤ L' ∧ ∀ x ∈ T, x ∈ Set.range L'.incl := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨L, le_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a T _ ih =>
    obtain ⟨L', h1, h2⟩ := ih
    obtain ⟨L'', h3, y, hy⟩ := (hDir kk g K).2.1 L' a
    refine ⟨L'', le_trans h1 h3, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨y, hy⟩
    · exact mem_range_inclusion_mono h3 (h2 x hx)

theorem exists_le_forall_mem_subfield (hDir : FieldFormsDirected.{u}) (L : FunctionFieldForm g K) (T : Finset g.Eb) : ∃ L' : FunctionFieldForm g K, L ≤ L' ∧ ∀ x ∈ T, x ∈ L'.E := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨L, le_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a T _ ih =>
    obtain ⟨L', h1, h2⟩ := ih
    obtain ⟨L'', h3, hy⟩ := (hDir kk g K).2.2 L' a
    refine ⟨L'', le_trans h1 h3, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hy
    · exact subfield_mono h3 (h2 x hx)

theorem exists_le_hasLogCoordOfLevel (hDir : FieldFormsDirected.{u}) (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hG : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g K) R) :
    ∃ L' : FunctionFieldForm g K, L ≤ L' ∧ HasLogCoordOfLevel L' R := by
  classical
  obtain ⟨C⟩ := hG
  obtain ⟨L', h1, h2⟩ := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.exists_le_forall_mem_range_inclusion hDir L (Finset.univ.image (fun i => (C.e i : K)) ∪ Finset.univ.image C.y ∪ Finset.univ.image C.W)
  obtain ⟨L'', h3, h4⟩ := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.exists_le_forall_mem_subfield hDir L' (Finset.univ.image (fun q : Fin C.m × Fin C.r => (C.t q.1 q.2 : g.Eb)))
  refine ⟨L'', le_trans h1 h3, C, fun a => mem_range_inclusion_mono h3 (h2 _ ?_), fun a => mem_range_inclusion_mono h3 (h2 _ ?_),
    fun a => mem_range_inclusion_mono h3 (h2 _ ?_), fun s a => h4 _ (Finset.mem_image.2 ⟨(s, a), Finset.mem_univ _, rfl⟩)⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩))
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩)

theorem le_of_mem_spec {A R : Subalgebra g.vE.integer K} (h : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts in
theorem exists_isUnitIn_forall_hasLogCoordOfLevel (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (hLevelPropertiesOfDiscrete : LevelPropertiesOfDiscrete g) (hDn : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordDescends.{u})
    (L : FunctionFieldForm g K) (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : FormModel L V) (hs : s.VerticalPointsBijective)
    (hF : IsFunctionField g K) (hG : ∀ R ∈ V, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g K) R) (A : Subalgebra g.vE.integer K) (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A)
    (hAV : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ V) (hAL : IsChartDefinedOverForm L A) (R : Subalgebra g.vE.integer K) (hRA : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) (hRv : IsVertical g R)
    (hGL : HasLogCoordOfLevel L R) :
    ∃ f ∈ A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R f ∧ ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, IsVertical g R' → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R' f → HasLogCoordOfLevel L R' := by
  classical
  have hB := hLevelPropertiesOfDiscrete.specLocalization_properties L.toDiscreteSubfieldOver
  have hVar := hLevelPropertiesOfDiscrete.varietyProperties L.toDiscreteSubfieldOver
  obtain ⟨hA', hA'X⟩ := s.chart A hA hAV hAL
  have hspec : ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, L.restrictSubalgebra R' ∈ spec (L.restrictSubalgebra A) := fun R' hR' =>
    hVar.chart_mem s.var hA'X (s.sub R' (hAV hR')) fun a ha => le_of_mem_spec hR' ha
  obtain ⟨C, he, hy, hW, ht⟩ := hGL
  obtain ⟨C', -⟩ := hDn p kk g K L R hF hRv (hs.1 R (hAV hRA) hRv) C he hy hW ht
  have hpA : L.uniformizerForm ∈ L.restrictSubalgebra A := (L.restrictSubalgebra A).algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer)
  have hGen : IsGeneratedOn (L.restrictSubalgebra A) L.uniformizerIdeal {L.uniformizerForm} := ⟨Set.singleton_subset_iff.2 hpA, fun _ _ => rfl⟩
  obtain ⟨s₁, hs₁A, hs₁U, a₀, hLC⟩ :=
    ValuedFieldAxioms.logChartNearGoodPoint L.valuation (hLevelPropertiesOfDiscrete.valuedFieldFoundations L.toDiscreteSubfieldOver) (hLevelPropertiesOfDiscrete.inf L.toDiscreteSubfieldOver) L.FormField L.uniformizerIdeal (L.restrictSubalgebra A) (L.restrictSubalgebra R) hA' (hspec R hRA)
      ⟨{L.uniformizerForm}, Set.finite_singleton _, hGen⟩ C'
  have hA₂ := hB.away_chart hA' hs₁A hs₁U.2.1
  refine ⟨L.incl s₁, hs₁A, isUnitIn_inclusion_of_isUnitIn_restrict L R hs₁U, fun R' hR' hv' hU' => ?_⟩
  have hS₂ : L.restrictSubalgebra R' ∈ spec (away (L.restrictSubalgebra A) s₁) := by
    rw [hA₂.2]; exact ⟨hspec R' hR', isUnitIn_restrictSubalgebra_of_isUnitIn_inclusion L R' hU'⟩
  obtain ⟨C₁⟩ := hG R' (hAV hR')
  exact hasLogCoordOfLevel_of_isLogChart p hLevelPropertiesOfDiscrete L hF _ C'.e C'.monoid C'.y C'.W a₀ hLC R' hv' (hs.1 R' (hAV hR') hv') ⟨_, C₁.maxl.symm⟩ hS₂
end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
