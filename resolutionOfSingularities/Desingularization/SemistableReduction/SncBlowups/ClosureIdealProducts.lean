import Desingularization.SemistableReduction.SncBlowups.LogRegularCoherentIdeals
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def listProdClosureIdeal : List (Subalgebra k K) → Desingularization.LogRegularModels.IdealSheaf k K
  | [] => oneIdeal
  | ξ :: l => mulIdeal (closureIdeal ξ) (listProdClosureIdeal l)

lemma closureIdeal_subset (ξ R : Subalgebra k K) : closureIdeal ξ R ⊆ R := fun _ hf => hf.1

lemma one_mem_closureIdeal_of_not_le {ξ R : Subalgebra k K} (h : ¬ R ≤ ξ) : (1 : K) ∈ closureIdeal ξ R :=
  ⟨R.one_mem, fun h' => absurd h' h⟩

lemma mulIdeal_subset {I J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hI : I R ⊆ R) (hJ : J R ⊆ R) :
    mulIdeal I J R ⊆ R :=
  spanIn_subset_coe (by rintro _ ⟨a, ha, b, hb, rfl⟩; exact R.mul_mem (hI ha) (hJ hb))

lemma one_mem_mulIdeal {I J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hI : (1 : K) ∈ I R)
    (hJ : (1 : K) ∈ J R) : (1 : K) ∈ mulIdeal I J R :=
  subset_spanIn _ ⟨1, hI, 1, hJ, (mul_one 1).symm⟩

lemma listProdClosureIdeal_subset (l : List (Subalgebra k K)) (R : Subalgebra k K) : listProdClosureIdeal l R ⊆ R := by
  induction l with
  | nil => exact subset_rfl
  | cons ξ l ih => exact mulIdeal_subset (closureIdeal_subset ξ R) ih

lemma one_mem_listProdClosureIdeal (l : List (Subalgebra k K)) {R : Subalgebra k K} (h : ∀ ξ ∈ l, ¬ R ≤ ξ) :
    (1 : K) ∈ listProdClosureIdeal l R := by
  induction l with
  | nil => exact R.one_mem
  | cons ξ l ih =>
    exact one_mem_mulIdeal (one_mem_closureIdeal_of_not_le (h ξ (List.mem_cons_self ..)))
      (ih fun ξ' h' => h ξ' (List.mem_cons_of_mem _ h'))

lemma exists_le_of_one_not_mem_listProdClosureIdeal (l : List (Subalgebra k K)) {R : Subalgebra k K}
    (h : (1 : K) ∉ listProdClosureIdeal l R) : ∃ ξ ∈ l, R ≤ ξ := by
  by_contra h'
  push Not at h'
  exact h (one_mem_listProdClosureIdeal l h')

lemma listProdClosureIdeal_subset_nonUnits (hB : SubalgebraSpectrumProperties k) (l : List (Subalgebra k K)) {ξ : Subalgebra k K} (hξ : ξ ∈ l)
    (hloc : BirationalAlgebra.IsLocalSubalgebra ξ) : listProdClosureIdeal l ξ ⊆ Desingularization.LogRegularModels.nonUnits ξ := by
  induction l with
  | nil => simp at hξ
  | cons ξ'' l ih =>
    apply spanIn_subset_of_subset_of_spanIn_eq _ (hB.nonU_add hloc)
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rcases List.mem_cons.1 hξ with rfl | h
    · exact mul_mem_nonUnits (ha.2 le_rfl) (listProdClosureIdeal_subset l _ hb)
    · rw [mul_comm]; exact mul_mem_nonUnits (ih h hb) (closureIdeal_subset ξ'' ξ ha)

end

section
variable {k : Type u} [Field k]

lemma isStable_oneIdeal (hSO : IsStableUnderIdealOps k) (A : LocalizedFrame k) : A.IsStable oneIdeal := by
  have hπ := (hSO A.K A.j A.F A.c).1
  rw [← powIdeal_zero A.F.π]
  exact ((hSO A.K A.j A.F A.c).2 _ _ hπ hπ).2.2 0

lemma isStable_listProdClosureIdeal (hSO : IsStableUnderIdealOps k) (A : LocalizedFrame k) (l : List (Subalgebra k A.K))
    (h : ∀ ξ ∈ l, A.IsStable (closureIdeal ξ)) : A.IsStable (listProdClosureIdeal l) := by
  induction l with
  | nil => exact isStable_oneIdeal hSO A
  | cons ξ l ih =>
    exact ((hSO A.K A.j A.F A.c).2 _ _ (h ξ (List.mem_cons_self ..))
      (ih fun ξ' h' => h ξ' (List.mem_cons_of_mem _ h'))).2.1

lemma isMonomialIdeal_oneIdeal (hSO : IsStableUnderIdealOps k) (hMonomialIdeal : MonomialIdealProperties k) (A : LocalizedFrame k) {R : Subalgebra k A.K}
    (hR : R ∈ A.space) : Desingularization.LogRegularModels.IsMonomialIdeal A.F.π oneIdeal R := by
  obtain ⟨-, -, -, c4, c5, -⟩ := hMonomialIdeal A
  have hπ := c5 _ (hSO A.K A.j A.F A.c).1.1 R hR (A.pp R hR)
  rw [← powIdeal_zero A.F.π]
  exact (c4 R hR _ _ hπ hπ).2.2 0

lemma isMonomialIdeal_listProdClosureIdeal (hSO : IsStableUnderIdealOps k) (hMonomialIdeal : MonomialIdealProperties k) (A : LocalizedFrame k) (l : List (Subalgebra k A.K))
    {R : Subalgebra k A.K} (hR : R ∈ A.space) (h : ∀ ξ ∈ l, Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (closureIdeal ξ) R) :
    Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (listProdClosureIdeal l) R := by
  induction l with
  | nil => exact isMonomialIdeal_oneIdeal hSO hMonomialIdeal A hR
  | cons ξ l ih =>
    exact ((hMonomialIdeal A).2.2.2.1 R hR _ _ (h ξ (List.mem_cons_self ..))
      (ih fun ξ' h' => h ξ' (List.mem_cons_of_mem _ h'))).1

end
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum
