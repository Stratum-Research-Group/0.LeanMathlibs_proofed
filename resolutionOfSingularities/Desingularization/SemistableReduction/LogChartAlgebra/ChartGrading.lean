import Desingularization.SemistableReduction.LogChartAlgebra.IdealSpanAndRadical
namespace Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def chartGrading {j} (G : Desingularization.LogRegularModels.TorusGrading k K j) (A : Subalgebra k K) (l : Lex (Fin j → ℤ)) : Submodule k A :=
  (G.pc (ofLex l)).comap A.val.toLinearMap

theorem mem_chartGrading_iff {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {A : Subalgebra k K} {l} {x : A} : x ∈ chartGrading G A l ↔ (x : K) ∈ G.pc (ofLex l) :=
  Iff.rfl

instance instGradedMonoidChartGrading {j} (G : Desingularization.LogRegularModels.TorusGrading k K j) (A : Subalgebra k K) : SetLike.GradedMonoid (chartGrading G A) where
  one_mem := by rw [mem_chartGrading_iff]; simpa using G.one
  mul_mem := fun i i' a b ha hb => by
    rw [mem_chartGrading_iff] at *
    simpa using G.mul _ _ _ _ ha hb

theorem iSupIndep_chartGrading {j} (G : Desingularization.LogRegularModels.TorusGrading k K j) (A : Subalgebra k K) : iSupIndep (chartGrading G A) := by
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have h1 : (⨆ (l : Lex (Fin j → ℤ)) (_ : l ≠ i), chartGrading G A l) ≤
      (⨆ (l : Fin j → ℤ) (_ : l ≠ ofLex i), G.pc l).comap A.val.toLinearMap := by
    refine iSup₂_le fun l hl => Submodule.comap_mono ?_
    exact le_iSup₂ (f := fun (l' : Fin j → ℤ) (_ : l' ≠ ofLex i) => G.pc l') (ofLex l)
      (fun h => hl (by simpa using congrArg toLex h))
  have := (Submodule.disjoint_def.1 ((iSupIndep_def.1 G.indep) (ofLex i))) (x : K) hx (h1 hx')
  exact Subtype.ext this

theorem iSup_chartGrading_eq_top (hG : GradingProperties k) {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {A : Subalgebra k K} (hA : G.IsInvariant A) :
    iSup (chartGrading G A) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨s, c, hc, hx⟩ := hG.decomp hA x.2
  have e : x = ∑ l ∈ s, (⟨c l, (hc l).2⟩ : A) := Subtype.ext (by simp [hx])
  rw [e]
  exact Submodule.sum_mem _ fun l _ => Submodule.mem_iSup_of_mem (toLex l) (show c l ∈ G.pc (ofLex (toLex l)) from (hc l).1)

theorem rad_eq_spanIn_homogeneous (hG : GradingProperties k) {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {A : Subalgebra k K} (hA : G.IsInvariant A) {T : Set K}
    (hT : T ⊆ A) (hTh : ∀ t ∈ T, IsHomogeneous G t) : Desingularization.LogRegularModels.radical A T = Desingularization.LogRegularModels.spanIn A {y | y ∈ Desingularization.LogRegularModels.radical A T ∧ IsHomogeneous G y} := by
  let _ : DecidableEq (Lex (Fin j → ℤ)) := fun a b => LinearOrder.toDecidableEq a b
  have hInt : DirectSum.IsInternal (chartGrading G A) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_chartGrading G A) (iSup_chartGrading_eq_top hG hA)
  let _ : GradedRing (chartGrading G A) := { toGradedMonoid := instGradedMonoidChartGrading G A, toDecomposition := hInt.chooseDecomposition }
  have hH : {y | y ∈ Desingularization.LogRegularModels.radical A T ∧ IsHomogeneous G y} ⊆ A := fun y hy => hy.1.1
  apply Set.Subset.antisymm _ (by
    calc Desingularization.LogRegularModels.spanIn A {y | y ∈ Desingularization.LogRegularModels.radical A T ∧ IsHomogeneous G y} ⊆ Desingularization.LogRegularModels.spanIn A (Desingularization.LogRegularModels.radical A T) := spanIn_subset_spanIn_of_le le_rfl fun y hy => subset_spanIn _ _ hy.1
      _ = Desingularization.LogRegularModels.radical A T := spanIn_rad hT)
  intro x hx
  have hxA : x ∈ A := hx.1
  have hx' : (⟨x, hxA⟩ : A) ∈ (idealSpan A T).radical := (mem_rad_iff_mem_radical hT).1 hx
  have hhom : (idealSpan A T).IsHomogeneous (chartGrading G A) := Ideal.homogeneous_span (chartGrading G A) _ fun y hy => by
    obtain ⟨l, hl⟩ := hTh y hy
    exact ⟨toLex l, hl⟩
  have hrad := hhom.radical
  rw [← hrad.toIdeal_homogeneousCore_eq_self] at hx'
  show x ∈ Desingularization.LogRegularModels.spanIn A _
  rw [show x = ((⟨x, hxA⟩ : A) : K) from rfl, mem_spanIn_iff_mem_idealSpan hH]
  refine (Ideal.span_le.2 ?_) hx'
  rintro _ ⟨⟨z, hz⟩, hzI, rfl⟩
  obtain ⟨i, hi⟩ := hz
  exact Ideal.subset_span (show ((z : A) : K) ∈ {y | y ∈ Desingularization.LogRegularModels.radical A T ∧ IsHomogeneous G y} from ⟨(mem_rad_iff_mem_radical hT).2 hzI, ofLex i, hi⟩)

end Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings
