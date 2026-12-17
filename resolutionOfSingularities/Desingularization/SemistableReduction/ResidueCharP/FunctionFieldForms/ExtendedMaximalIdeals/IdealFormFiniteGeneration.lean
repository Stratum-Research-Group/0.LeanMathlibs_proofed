import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.Noetherian
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IdealDefinedOverForm
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem exists_finite_span_eq_of_isIdealDefinedOverForm {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (A : Subalgebra g.vE.integer K) (hFG : A.FG) (hch : IsChartDefinedOverForm L A) (I : Set K) (hIA : I ⊆ A) (hI : IsIdealDefinedOverForm L A I) :
    ∃ T : Set K, T.Finite ∧ T ⊆ I ∧ I = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T := by
  classical
  haveI := isNoetherianRing_restrictSubalgebra L A hFG hch
  have hdn := span_restrictSubalgebra_restrictSet_eq L A I hI
  have hmem : ∀ y ∈ Ideal.span {y : L.restrictSubalgebra A | (y : L.FormField) ∈ L.restrictSet I}, (y : L.FormField) ∈ L.restrictSet I := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => show L.incl 0 ∈ I; rw [map_zero]; exact zero_mem_of_isIdealDefinedOverForm hI
    | add x y _ _ hx hy => show L.incl ((x : L.FormField) + y) ∈ I; rw [map_add]; exact add_mem_of_isIdealDefinedOverForm hI hx hy
    | smul r x _ hx => show L.incl ((r : L.FormField) * x) ∈ I; rw [map_mul]; exact mul_mem_of_isIdealDefinedOverForm hI r.2 hx
  obtain ⟨t, ht⟩ := (isNoetherianRing_iff_ideal_fg _).mp inferInstance
    (Ideal.span {y : L.restrictSubalgebra A | (y : L.FormField) ∈ L.restrictSet I})
  have htI : ∀ y ∈ t, L.incl (y : L.FormField) ∈ I :=
    fun y hy => hmem y (ht ▸ Ideal.subset_span (Finset.mem_coe.mpr hy))
  refine ⟨(fun y : L.restrictSubalgebra A => L.incl (y : L.FormField)) '' (t : Set (L.restrictSubalgebra A)), t.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact htI y hy
  · apply Set.Subset.antisymm
    · intro x hx
      have hx' := (mem_iff_mem_span_of_isIdealDefinedOverForm hI x).mp hx
      refine Submodule.span_le.mpr ?_ hx'
      rintro _ ⟨y, hy, rfl⟩
      have hyA : y ∈ L.restrictSubalgebra A := hIA hy
      have hyJ : (⟨y, hyA⟩ : L.restrictSubalgebra A) ∈ Ideal.span (t : Set (L.restrictSubalgebra A)) := by
        rw [ht]
        exact Ideal.subset_span hy
      have key : ∀ w ∈ Ideal.span (t : Set (L.restrictSubalgebra A)), L.incl (w : L.FormField) ∈
          Submodule.span A ((fun y : L.restrictSubalgebra A => L.incl (y : L.FormField)) '' (t : Set (L.restrictSubalgebra A))) := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
        | zero => show L.incl 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _
        | add x y _ _ hx hy =>
          show L.incl ((x : L.FormField) + y) ∈ _
          rw [map_add]
          exact Submodule.add_mem _ hx hy
        | smul r x _ hx =>
          show L.incl ((r : L.FormField) * x) ∈ _
          rw [map_mul]
          exact Submodule.smul_mem _ (L.restrictSubalgebraHom A r) hx
      exact key _ hyJ
    · intro x hx
      have hx' : x ∈ Submodule.span A
          ((fun y : L.restrictSubalgebra A => L.incl (y : L.FormField)) '' (t : Set (L.restrictSubalgebra A))) := hx
      refine mem_of_mem_span_of_subset_closed A I _ (zero_mem_of_isIdealDefinedOverForm hI) (fun a ha b hb => add_mem_of_isIdealDefinedOverForm hI ha hb)
        (fun r hr a ha => mul_mem_of_isIdealDefinedOverForm hI hr ha) ?_ x hx'
      rintro _ ⟨y, hy, rfl⟩
      exact htI y hy

end Desingularization.SemistableReduction.LevelIdeals
