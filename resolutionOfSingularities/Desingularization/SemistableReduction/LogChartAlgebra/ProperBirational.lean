import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
namespace Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem dominates_trans {R R' R'' : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates R'' R') (h2 : Desingularization.LogRegularModels.Dominates R' R) : Desingularization.LogRegularModels.Dominates R'' R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem liesOver_trans {W W' W'' : Desingularization.LogRegularModels.Model k K} (h1 : LiesOver W'' W') (h2 : LiesOver W' W) : LiesOver W'' W := by
  intro R hR
  obtain ⟨R', hR', d1⟩ := h1 R hR
  obtain ⟨R0, hR0, d2⟩ := h2 R' hR'
  exact ⟨R0, hR0, dominates_trans d1 d2⟩

theorem isProperBirational_comp {W W' W'' : Desingularization.LogRegularModels.Model k K} (h1 : IsProperBirational W' W) (h2 : IsProperBirational W'' W') : IsProperBirational W'' W := by
  refine ⟨liesOver_trans h2.1 h1.1, fun O hO hR => ?_⟩
  obtain ⟨R', hR', d⟩ := h1.2 O hO hR
  exact h2.2 O hO ⟨R', hR', d⟩

theorem isPoint_of_mem_variety (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  exact ⟨A, hA, hRA⟩

theorem isLocalSubalgebra_of_mem_variety (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R} (hR : R ∈ W) : IsLocalSubalgebra R :=
  (hB.pt (isPoint_of_mem_variety hV hW hR)).1

theorem isNormal_of_mem_variety (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R} (hR : R ∈ W) : IsNormal R :=
  (hB.pt (isPoint_of_mem_variety hV hW hR)).2.1

theorem isOpenIn_self (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) : Desingularization.LogRegularModels.IsOpenSubspace W W :=
  ⟨Set.Subset.rfl, fun _ hR => hV.pt hW hR⟩

theorem le_of_mem_spec (hB : SubalgebraSpectrumProperties k) {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R :=
  (hB.spec_iff.1 h).2.1

theorem dominates_of_isProperBirational_of_isValuationSubalgebra {W W' : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hM : IsProperBirational W' W) {R R' O : Subalgebra k K}
    (hR : R ∈ W) (hR' : R' ∈ W') (hO : IsValuationSubalgebra O) (dR : Desingularization.LogRegularModels.Dominates O R) (dR' : Desingularization.LogRegularModels.Dominates O R') :
    Desingularization.LogRegularModels.Dominates R' R := by
  obtain ⟨R1, hR1, d1⟩ := hM.1 R' hR'
  have e := hW.2 R hR R1 hR1 O hO dR (dominates_trans dR' d1)
  rw [e]
  exact d1

theorem exists_dominates_of_isProperBirational (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {W W' : Desingularization.LogRegularModels.Model k K} {R} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hM : IsProperBirational W' W)
    (hR : R ∈ W) : ∃ R' ∈ W', Desingularization.LogRegularModels.Dominates R' R := by
  obtain ⟨O, hO, dO⟩ := hB.val_ex (isLocalSubalgebra_of_mem_variety hB hV hW hR)
  obtain ⟨R', hR', d'⟩ := hM.2 O hO ⟨R, hR, dO⟩
  exact ⟨R', hR', dominates_of_isProperBirational_of_isValuationSubalgebra hW hM hR hR' hO dO d'⟩

theorem subset_integralClosure (hC : IntegralClosureProperties k) {R : Subalgebra k K} {I : Set K} : I ⊆ Desingularization.LogRegularModels.integralClosureIdeal R I :=
  fun _ hx => (hC.span (R := R) (I := I)).2.2.1 (subset_span hx)

theorem mem_integralClosure_iff_forall_dominates (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hC : IntegralClosureProperties k) {W W' : Desingularization.LogRegularModels.Model k K} {R} {I : Set K} {f : K}
    (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hM : IsProperBirational W' W) (hL : ∀ R' ∈ W', IsLocalSubalgebra R') (hR : R ∈ W) :
    f ∈ Desingularization.LogRegularModels.integralClosureIdeal R I ↔ ∀ R' ∈ W', Desingularization.LogRegularModels.Dominates R' R → f ∈ Desingularization.LogRegularModels.integralClosureIdeal R' I := by
  constructor
  · intro hf R' _ d
    exact hC.mono d.1 (subset_integralClosure hC) hf
  · intro h
    refine (hC.val_dom (isLocalSubalgebra_of_mem_variety hB hV hW hR)).2 fun O hO dO => ?_
    obtain ⟨R', hR', d'⟩ := hM.2 O hO ⟨R, hR, dO⟩
    exact (hC.val_dom (hL R' hR')).1 (h R' hR' (dominates_of_isProperBirational_of_isValuationSubalgebra hW hM hR hR' hO dO d')) O hO d'

end Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupProperties
