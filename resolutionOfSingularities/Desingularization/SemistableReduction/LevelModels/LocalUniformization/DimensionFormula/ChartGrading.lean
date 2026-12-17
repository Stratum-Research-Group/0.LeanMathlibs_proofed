import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.RadicalsOfSpans
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def chartGrading {j} (G : TorusGrading vk K j) (A : Subalgebra vk.integer K) (l : Lex (Fin j → ℤ)) : Submodule vk.integer A :=
  ((G.pc (ofLex l)).restrictScalars vk.integer).comap A.val.toLinearMap

theorem mem_chartGrading_iff {j} {G : TorusGrading vk K j} {A : Subalgebra vk.integer K} {l} {x : A} : x ∈ chartGrading G A l ↔ (x : K) ∈ G.pc (ofLex l) :=
  Iff.rfl

instance instGradedMonoidChartGrading {j} (G : TorusGrading vk K j) (A : Subalgebra vk.integer K) : SetLike.GradedMonoid (chartGrading G A) where
  one_mem := by rw [mem_chartGrading_iff]; simpa using G.one
  mul_mem := fun i i' a b ha hb => by
    rw [mem_chartGrading_iff] at *
    simpa using G.mul _ _ _ _ ha hb

theorem iSupIndep_chartGrading {j} (G : TorusGrading vk K j) (A : Subalgebra vk.integer K) : iSupIndep (chartGrading G A) := by
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have h1 : (⨆ (l : Lex (Fin j → ℤ)) (_ : l ≠ i), chartGrading G A l) ≤
      ((⨆ (l : Fin j → ℤ) (_ : l ≠ ofLex i), G.pc l).restrictScalars vk.integer).comap A.val.toLinearMap := by
    refine iSup₂_le fun l hl => Submodule.comap_mono ?_
    intro y hy
    exact (le_iSup₂ (f := fun (l' : Fin j → ℤ) (_ : l' ≠ ofLex i) => G.pc l') (ofLex l)
      (fun h => hl (by simpa using congrArg toLex h))) hy
  have := (Submodule.disjoint_def.1 ((iSupIndep_def.1 G.indep) (ofLex i))) (x : K) hx (h1 hx')
  exact Subtype.ext this

theorem iSup_homogeneousParts_eq_top_of_isHomogeneousSubalgebra (hG : GradedSubalgebraProperties vk) {j} {G : TorusGrading vk K j} {A : Subalgebra vk.integer K} (hA : G.IsHomogeneousSubalgebra A) :
    iSup (chartGrading G A) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨s, c, hc, hx⟩ := hG.decomp hA x.2
  have e : x = ∑ l ∈ s, (⟨c l, (hc l).2⟩ : A) := Subtype.ext (by simp [hx])
  rw [e]
  exact Submodule.sum_mem _ fun l _ => Submodule.mem_iSup_of_mem (toLex l) (show c l ∈ G.pc (ofLex (toLex l)) from (hc l).1)

theorem radical_eq_span_homogeneous (hG : GradedSubalgebraProperties vk) {j} {G : TorusGrading vk K j} {A : Subalgebra vk.integer K} (hA : G.IsHomogeneousSubalgebra A) {T : Set K}
    (hT : T ⊆ A) (hTh : ∀ t ∈ T, IsHomogeneous G t) : radical A T = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A {y | y ∈ radical A T ∧ IsHomogeneous G y} := by
  let _ : DecidableEq (Lex (Fin j → ℤ)) := fun a b => LinearOrder.toDecidableEq a b
  have hInt : DirectSum.IsInternal (chartGrading G A) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_chartGrading G A) (iSup_homogeneousParts_eq_top_of_isHomogeneousSubalgebra hG hA)
  let _ : GradedRing (chartGrading G A) := { toGradedMonoid := instGradedMonoidChartGrading G A, toDecomposition := hInt.chooseDecomposition }
  have hH : {y | y ∈ radical A T ∧ IsHomogeneous G y} ⊆ A := fun y hy => hy.1.1
  apply Set.Subset.antisymm _ (by
    calc Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A {y | y ∈ radical A T ∧ IsHomogeneous G y} ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A (radical A T) := span_subset_span_of_le_of_subset le_rfl fun y hy => subset_span _ _ hy.1
      _ = radical A T := span_radical hT)
  intro x hx
  have hxA : x ∈ A := hx.1
  have hx' : (⟨x, hxA⟩ : A) ∈ (spanIdeal A T).radical := (coe_mem_radical_iff_mem_radical_spanIdeal hT).1 hx
  have hhom : (spanIdeal A T).IsHomogeneous (chartGrading G A) := Ideal.homogeneous_span (chartGrading G A) _ fun y hy => by
    obtain ⟨l, hl⟩ := hTh y hy
    exact ⟨toLex l, hl⟩
  have hrad := hhom.radical
  rw [← hrad.toIdeal_homogeneousCore_eq_self] at hx'
  show x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A _
  rw [show x = ((⟨x, hxA⟩ : A) : K) from rfl, coe_mem_span_iff_mem_spanIdeal hH]
  refine (Ideal.span_le.2 ?_) hx'
  rintro _ ⟨⟨z, hz⟩, hzI, rfl⟩
  obtain ⟨i, hi⟩ := hz
  exact Ideal.subset_span (show ((z : A) : K) ∈ {y | y ∈ radical A T ∧ IsHomogeneous G y} from ⟨(coe_mem_radical_iff_mem_radical_spanIdeal hT).2 hzI, ofLex i, hi⟩)

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings
