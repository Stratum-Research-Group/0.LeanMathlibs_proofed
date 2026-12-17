import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels.Normalization
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem genericPoint_mem_of_mem {W : S.Opens} {x : S} (hx : x ∈ W) : genericPoint S ∈ W :=
  ((genericPoint_spec S).specializes (Set.mem_univ x)).mem_open W.2 hx

theorem stalkToFunctionField_germ {W : S.Opens} {x : S} (hx : x ∈ W) (b : Γ(S, W)) :
    (stalkToFunctionField x).hom ((S.presheaf.germ W x hx).hom b) = (S.presheaf.germ W (genericPoint S) (genericPoint_mem_of_mem hx)).hom b := by
  simp only [stalkToFunctionField]
  exact TopCat.Presheaf.germ_stalkSpecializes_apply S.presheaf hx _ b

noncomputable def stalkToField (x : S) : S.presheaf.stalk x →+* K := M.φ.comp (stalkToFunctionField x).hom

theorem algebraMap_mem_range_stalkToField (x : S) (c : k) : algebraMap k K c ∈ Set.range (stalkToField M x) := by
  rw [← M.kcomp c]
  refine ⟨(S.presheaf.germ ⊤ x trivial).hom ((M.s.appTop).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)), ?_⟩
  simp only [stalkToField, RingHom.comp_apply]
  exact congrArg M.φ (stalkToFunctionField_germ (show x ∈ (⊤ : S.Opens) from trivial) _)

theorem mem_stalkSubalgebra_iff {x : S} {y : K} : y ∈ M.stalkSubalgebra x ↔ ∃ a, stalkToField M x a = y := by
  constructor
  · intro hy
    let T : Subalgebra k K :=
      { (stalkToField M x).range with
        algebraMap_mem' := fun c => by
          obtain ⟨a, ha⟩ := algebraMap_mem_range_stalkToField M x c
          exact ⟨a, ha⟩ }
    have : M.stalkSubalgebra x ≤ T := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    obtain ⟨a, ha⟩ := this hy
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    exact Algebra.subset_adjoin ⟨a, rfl⟩

theorem stalkToField_mem_stalkSubalgebra {x : S} (a : S.presheaf.stalk x) : stalkToField M x a ∈ M.stalkSubalgebra x := (mem_stalkSubalgebra_iff M).2 ⟨a, rfl⟩

end Desingularization.SemistableReduction.SchemeModels.Normalization
