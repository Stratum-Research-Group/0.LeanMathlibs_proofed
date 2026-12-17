import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ComapLocalizationFraction
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FunctionFieldForm.exists_mul_eq_embedding_mem (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hA : IsChartDefinedOver L A)
    (hF : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x * b = a) (x' : L.formField) :
    ∃ a d : L.formField, L.incl a ∈ A ∧ L.incl d ∈ A ∧ d ≠ 0 ∧ x' * d = a := by
  classical
  obtain ⟨a0, ha0, b0, hb0A, hb0, hab⟩ := hF (L.incl x')
  set D : Set K := fractionalColon (A : Set K) (L.spanImage A (({x'} : Finset L.formField) : Set L.formField)) ∩ (A : Set K) with hDdef
  have hD : IsIdealDefinedOver L A D :=
    isIdealDefinedOver_inter_of_isChartDefinedOver existsFreeBasisStartingWithOne linearDisjoint_symm hA (fractionalColonDefinedOver kk g K L A (Or.inl hA) (A : Set K) {x'} (isIdealDefinedOver_self L A))
      (isIdealDefinedOver_self L A)
  have hxU : L.incl x' ∈ L.spanImage A (({x'} : Finset L.formField) : Set L.formField) :=
    Submodule.subset_span ⟨x', by simp, rfl⟩
  have hb0D : b0 ∈ D := by
    refine ⟨fun j hj => ?_, hb0A⟩
    change j ∈ (Submodule.span A (L.incl '' (({x'} : Finset L.formField) : Set L.formField)) : Set K) at hj
    rw [Finset.coe_singleton, Set.image_singleton] at hj
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hj
    rw [Subalgebra.smul_def, smul_eq_mul, mul_comm b0, mul_assoc, hab]
    exact A.mul_mem r.2 ha0
  obtain ⟨n, c, u, hc, hu, hrep⟩ := exists_sum_embedding_of_mem_of_isIdealDefinedOver hA hD hb0D
  have huA : ∀ i, L.incl (u i) ∈ A := fun i => (hu i).2
  by_contra hne
  apply hb0
  have hall : ∀ i, u i = 0 := by
    intro i
    by_contra hi
    exact hne ⟨x' * u i, u i, by rw [map_mul]; exact (hu i).1 _ hxU |> fun h => by rwa [mul_comm] at h,
      huA i, hi, rfl⟩
  rw [hrep]
  simp [hall]

end
end Desingularization.SemistableReduction.LevelSubrings
