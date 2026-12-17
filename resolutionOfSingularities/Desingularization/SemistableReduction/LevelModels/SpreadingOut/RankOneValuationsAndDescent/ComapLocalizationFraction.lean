import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FractionalColonDefinedOver
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IdealDefinedOver
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BaseChangeLocalization
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FractionWithNumerator
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FreeBasisExtension
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LinearDisjointSymm
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FunctionFieldForm.exists_mul_eq_of_mem_comapSubalgebra_localizationAt (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hA : IsChartDefinedOver L A) {p : Ideal A}
    (hp : p.IsPrime) {x' : L.formField} (hx : x' ∈ L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) :
    ∃ (a d : L.formField) (had : L.incl d ∈ A), L.incl a ∈ A ∧ (⟨L.incl d, had⟩ : A) ∉ p ∧ x' * d = a := by
  obtain ⟨a0, b0, hb0, hab⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hp (show L.incl x' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p from hx)
  set D : Set K := fractionalColon (A : Set K) (L.spanImage A (({x'} : Finset L.formField) : Set L.formField)) ∩ (A : Set K) with hDdef
  have hD : IsIdealDefinedOver L A D :=
    isIdealDefinedOver_inter_of_isChartDefinedOver existsFreeBasisStartingWithOne linearDisjoint_symm hA (fractionalColonDefinedOver kk g K L A (Or.inl hA) (A : Set K) {x'} (isIdealDefinedOver_self L A))
      (isIdealDefinedOver_self L A)
  have hxU : L.incl x' ∈ L.spanImage A (({x'} : Finset L.formField) : Set L.formField) :=
    Submodule.subset_span ⟨x', by simp, rfl⟩
  have hb0D : (b0 : K) ∈ D := by
    refine ⟨fun j hj => ?_, b0.2⟩
    change j ∈ (Submodule.span A (L.incl '' (({x'} : Finset L.formField) : Set L.formField)) : Set K) at hj
    rw [Finset.coe_singleton, Set.image_singleton] at hj
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hj
    rw [Subalgebra.smul_def, smul_eq_mul, mul_comm (b0 : K), mul_assoc, hab]
    exact A.mul_mem r.2 a0.2
  obtain ⟨n, c, u, hc, hu, hrep⟩ := exists_sum_embedding_of_mem_of_isIdealDefinedOver hA hD hb0D
  have huA : ∀ i, L.incl (u i) ∈ A := fun i => (hu i).2
  by_contra hne
  apply hb0
  have hall : ∀ i, (⟨L.incl (u i), huA i⟩ : A) ∈ p := by
    intro i
    by_contra hi
    exact hne ⟨x' * u i, u i, huA i, by rw [map_mul]; exact (hu i).1 _ hxU |> fun h => by rwa [mul_comm] at h,
      hi, rfl⟩
  have hb : b0 = ∑ i, (⟨algebraMap g.Eb K (c i), algebraMap_mem_subalgebra_of_valuation_le_one A (hc i)⟩ : A) * ⟨L.incl (u i), huA i⟩ := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul]
    exact hrep
  rw [hb]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hall i)

end
end Desingularization.SemistableReduction.LevelSubrings
