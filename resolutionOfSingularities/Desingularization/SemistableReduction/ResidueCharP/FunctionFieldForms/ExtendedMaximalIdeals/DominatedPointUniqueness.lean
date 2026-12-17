import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ValuationExtensionForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ExtendedMaximalIdeal
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.VerticalLocalizationForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IntegersSplit
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LinearIndependenceOverFieldForm
import Mathlib.RingTheory.Valuation.LocalSubring
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {vk : Valuation kk ℝ≥0} {F : Type u} [Field F] [Algebra kk F]

theorem exists_valuationSubring_dominates (O : Subalgebra vk.integer F) [IsLocalRing O] :
    ∃ V : Subalgebra vk.integer F, (∀ z : F, z ∈ V ∨ z⁻¹ ∈ V) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates V O := by
  let L : LocalSubring F := @LocalSubring.mk F _ O.toSubring (inferInstanceAs (IsLocalRing O))
  obtain ⟨B, hB⟩ := L.exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  have hle' : ∀ z : F, z ∈ O → z ∈ B := fun z hz => hle hz
  let V : Subalgebra vk.integer F :=
    { B.toSubring with algebraMap_mem' := fun c => hle' _ (O.algebraMap_mem c) }
  refine ⟨V, fun z => B.mem_or_inv_mem z, fun z hz => hle' z hz, ?_⟩
  rintro f ⟨hfO, hfn⟩
  refine ⟨hle' f hfO, ?_⟩
  rintro ⟨-, hf0, hfi⟩
  apply hfn
  refine ⟨hfO, hf0, ?_⟩
  have hu : IsUnit (Subring.inclusion hle ⟨f, hfO⟩) := by
    exact IsUnit.of_mul_eq_one (⟨f⁻¹, hfi⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hf0))
  obtain ⟨w, hw⟩ := hloc.map_nonunit _ hu
  have h1 : f * ((↑w⁻¹ : L.toSubring) : F) = 1 := by
    have := congrArg Subtype.val w.mul_inv
    rw [hw] at this
    simpa using this
  rw [inv_eq_of_mul_eq_one_right h1]
  exact (↑w⁻¹ : L.toSubring).2
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FormModel.isPointDefinedOverForm_of_isVertical {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L X)
    (R : Subalgebra g.vE.integer K) (hR : R ∈ X)
    (hV : IsVertical g R) : IsPointDefinedOverForm L R := by
  obtain ⟨t, -, ht, hX⟩ := s.cov
  rw [hX] at hR
  obtain ⟨A, hA, p, hp, rfl⟩ : ∃ A ∈ t, R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A := by simpa using hR
  exact (formOfVerticalLocalization_of_split_of_linearIndep integersSplitOverLevelIntegers linearIndepOverFieldFormOfLevelField kk g K L A p hp (ht A hA).2 hV).1

theorem FunctionFieldForm.isVertical_of_dominates_restrictSubalgebra (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K)
    (S' : Subalgebra L.valuation.integer L.FormField)
    (hpis : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S') (hd : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates S' (L.restrictSubalgebra R)) : IsVertical g R := by
  refine ⟨R.algebraMap_mem (⟨g.π, g.π_lt.le⟩ : g.vE.integer), fun ⟨_, _, hi⟩ => ?_⟩
  obtain ⟨y, _, hy1, hπ⟩ := L.unif g.π (L.le g.uniformizer_mem_discreteSubfield) g.π_lt
  have hy0 : y ≠ 0 := by rintro rfl; exact g.π_ne (by simpa using hπ)
  have hy0' : algebraMap g.Eb K y ≠ 0 := (map_ne_zero _).2 hy0
  have hϖ0 : algebraMap g.Eb K L.ϖ ≠ 0 := (map_ne_zero _).2 L.ne
  have hpis0 : L.uniformizerForm ≠ 0 := fun h0 => hϖ0 (by rw [← L.inclusion_uniformizerForm, h0, map_zero])
  have heq : (algebraMap g.Eb K L.ϖ)⁻¹ = algebraMap g.Eb K y * (algebraMap g.Eb K g.π)⁻¹ := by
    rw [hπ, map_mul, mul_inv, mul_left_comm, mul_inv_cancel₀ hy0', mul_one]
  have hmem : L.incl L.uniformizerForm⁻¹ ∈ R := by
    rw [map_inv₀, L.inclusion_uniformizerForm, heq]
    exact R.mul_mem (R.algebraMap_mem (⟨y, hy1⟩ : g.vE.integer)) hi
  exact hpis.2 ⟨hpis.1, hpis0, hd.1 (show L.uniformizerForm⁻¹ ∈ L.restrictSubalgebra R from hmem)⟩
end

end Desingularization.SemistableReduction.LevelIdeals
