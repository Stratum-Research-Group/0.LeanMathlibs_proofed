import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NoetherianSubfieldIntegers
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IdealDefinedOver
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem exists_finite_span_eq_of_isIdealDefinedOver {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)
    (A : Subalgebra g.vE.integer K) (hFG : A.FG) (hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) (I : Set K) (hIA : I ⊆ A) (hI : Desingularization.SemistableReduction.LevelSubrings.IsIdealDefinedOver L A I) :
    ∃ T : Set K, T.Finite ∧ T ⊆ I ∧ I = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T := by
  classical
  haveI := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isNoetherianRing_comapSubalgebra L A hFG hch
  have hdn := Desingularization.SemistableReduction.LevelSubrings.spanIn_comapSet_eq_of_isIdealDefinedOver L A I hI
  have hmem : ∀ y ∈ Ideal.span {y : L.comapSubalgebra A | (y : L.formField) ∈ L.comapSet I}, (y : L.formField) ∈ L.comapSet I := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => show L.incl 0 ∈ I; rw [map_zero]; exact Desingularization.SemistableReduction.LevelSubrings.zero_mem_of_isIdealDefinedOver hI
    | add x y _ _ hx hy => show L.incl ((x : L.formField) + y) ∈ I; rw [map_add]; exact Desingularization.SemistableReduction.LevelSubrings.add_mem_of_isIdealDefinedOver hI hx hy
    | smul r x _ hx => show L.incl ((r : L.formField) * x) ∈ I; rw [map_mul]; exact Desingularization.SemistableReduction.LevelSubrings.mul_mem_of_isIdealDefinedOver hI r.2 hx
  obtain ⟨t, ht⟩ := (isNoetherianRing_iff_ideal_fg _).mp inferInstance (Ideal.span {y : L.comapSubalgebra A | (y : L.formField) ∈ L.comapSet I})
  have htI : ∀ y ∈ t, L.incl (y : L.formField) ∈ I := fun y hy => hmem y (ht ▸ Ideal.subset_span (Finset.mem_coe.mpr hy))
  refine ⟨(fun y : L.comapSubalgebra A => L.incl (y : L.formField)) '' (t : Set (L.comapSubalgebra A)), t.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩; exact htI y hy
  · apply Set.Subset.antisymm
    · intro x hx
      have hx' := (Desingularization.SemistableReduction.LevelSubrings.mem_iff_mem_span_comapSet_of_isIdealDefinedOver hI x).mp hx
      refine Submodule.span_le.mpr ?_ hx'
      rintro _ ⟨y, hy, rfl⟩
      have hyA : y ∈ L.comapSubalgebra A := hIA hy
      have hyJ : (⟨y, hyA⟩ : L.comapSubalgebra A) ∈ Ideal.span (t : Set (L.comapSubalgebra A)) := by
        rw [ht]; exact Ideal.subset_span hy
      have key : ∀ w ∈ Ideal.span (t : Set (L.comapSubalgebra A)), L.incl (w : L.formField) ∈
          Submodule.span A ((fun y : L.comapSubalgebra A => L.incl (y : L.formField)) '' (t : Set (L.comapSubalgebra A))) := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
        | zero => show L.incl 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _
        | add x y _ _ hx hy => show L.incl ((x : L.formField) + y) ∈ _; rw [map_add]; exact Submodule.add_mem _ hx hy
        | smul r x _ hx =>
          show L.incl ((r : L.formField) * x) ∈ _
          rw [map_mul]
          exact Submodule.smul_mem _ (L.comapSubalgebraHom A r) hx
      exact key _ hyJ
    · intro x hx
      have hx' : x ∈ Submodule.span A ((fun y : L.comapSubalgebra A => L.incl (y : L.formField)) '' (t : Set (L.comapSubalgebra A))) := hx
      refine Desingularization.SemistableReduction.LevelSubrings.mem_of_mem_span_of_subset A I _ (Desingularization.SemistableReduction.LevelSubrings.zero_mem_of_isIdealDefinedOver hI) (fun a ha b hb => Desingularization.SemistableReduction.LevelSubrings.add_mem_of_isIdealDefinedOver hI ha hb) (fun r hr a ha => Desingularization.SemistableReduction.LevelSubrings.mul_mem_of_isIdealDefinedOver hI hr ha) ?_ x hx'
      rintro _ ⟨y, hy, rfl⟩; exact htI y hy

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
