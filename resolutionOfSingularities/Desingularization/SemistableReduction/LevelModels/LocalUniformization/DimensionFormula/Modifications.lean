import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupUniversalProperty
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem dominates_trans {R R' R'' : Subalgebra vk.integer K} (h1 : Dominates R'' R') (h2 : Dominates R' R) : Dominates R'' R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem over_trans {W W' W'' : ModelSpace vk K} (h1 : IsOver W'' W') (h2 : IsOver W' W) : IsOver W'' W := by
  intro R hR
  obtain ⟨R', hR', d1⟩ := h1 R hR
  obtain ⟨R0, hR0, d2⟩ := h2 R' hR'
  exact ⟨R0, hR0, dominates_trans d1 d2⟩

theorem isModification_trans {W W' W'' : ModelSpace vk K} (h1 : IsModification W' W) (h2 : IsModification W'' W') : IsModification W'' W := by
  refine ⟨over_trans h2.1 h1.1, fun O hO hR => ?_⟩
  obtain ⟨R', hR', d⟩ := h1.2 O hO hR
  exact h2.2 O hO ⟨R', hR', d⟩

theorem isPoint_of_isSeparatedVariety (hV : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  exact ⟨A, hA, hRA⟩

theorem isLocalSubalgebra_of_isSeparatedVariety (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R} (hR : R ∈ W) : IsLocalSubalgebra R :=
  (hB.pt (isPoint_of_isSeparatedVariety hV hW hR)).1

theorem normal_of_isSeparatedVariety (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R} (hR : R ∈ W) : IsNormal R :=
  (hB.pt (isPoint_of_isSeparatedVariety hV hW hR)).2.1

theorem isOpenSubspace_self_of_isSeparatedVariety (hV : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) : IsOpenSubspace W W :=
  ⟨Set.Subset.rfl, fun _ hR => hV.pt hW hR⟩

theorem le_of_mem_spec (hB : SpecLocalizationProperties vk) {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R :=
  (hB.spec_iff.1 h).2.1

theorem dominates_of_isModification {W W' : ModelSpace vk K} (hW : IsSeparatedVariety W) (hM : IsModification W' W) {R R' O : Subalgebra vk.integer K}
    (hR : R ∈ W) (hR' : R' ∈ W') (hO : IsValuationSubalgebra O) (dR : Dominates O R) (dR' : Dominates O R') :
    Dominates R' R := by
  obtain ⟨R1, hR1, d1⟩ := hM.1 R' hR'
  have e := hW.2 R hR R1 hR1 O hO dR (dominates_trans dR' d1)
  rw [e]; exact d1

theorem exists_dominates_of_isModification (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {W W' : ModelSpace vk K} {R} (hW : IsSeparatedVariety W) (hM : IsModification W' W)
    (hR : R ∈ W) : ∃ R' ∈ W', Dominates R' R := by
  obtain ⟨O, hO, dO⟩ := hB.val_ex (isLocalSubalgebra_of_isSeparatedVariety hB hV hW hR)
  obtain ⟨R', hR', d'⟩ := hM.2 O hO ⟨R, hR, dO⟩
  exact ⟨R', hR', dominates_of_isModification hW hM hR hR' hO dO d'⟩

theorem subset_integralClosureIdeal (hC : IntegralClosureOfIdealProperties vk) {R : Subalgebra vk.integer K} {I : Set K} : I ⊆ GlobalPrincipalization.integralClosureIdeal R I :=
  fun _ hx => (hC.span (R := R) (I := I)).2.2.1 (subset_span hx)

theorem mem_integralClosureIdeal_iff_of_isModification (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hC : IntegralClosureOfIdealProperties vk) {W W' : ModelSpace vk K} {R} {I : Set K} {f : K}
    (hW : IsSeparatedVariety W) (hM : IsModification W' W) (hL : ∀ R' ∈ W', IsLocalSubalgebra R') (hR : R ∈ W) :
    f ∈ GlobalPrincipalization.integralClosureIdeal R I ↔ ∀ R' ∈ W', Dominates R' R → f ∈ GlobalPrincipalization.integralClosureIdeal R' I := by
  constructor
  · intro hf R' _ d
    exact hC.mono d.1 (subset_integralClosureIdeal hC) hf
  · intro h
    refine (hC.val_dom (isLocalSubalgebra_of_isSeparatedVariety hB hV hW hR)).2 fun O hO dO => ?_
    obtain ⟨R', hR', d'⟩ := hM.2 O hO ⟨R, hR, dO⟩
    exact (hC.val_dom (hL R' hR')).1 (h R' hR' (dominates_of_isModification hW hM hR hR' hO dO d')) O hO d'

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupUniversalProperty
