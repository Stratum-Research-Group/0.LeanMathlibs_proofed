import Desingularization.SemistableReduction.SncBlowups.UnitQuotientOfMonomials
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ConsequencesOfCut
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals.ExistsSncLogCoordOfResidue
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable {R ξ : Subalgebra k K}

theorem mem_spanIn_singleton_iff {S : Subalgebra k L} {x f : L} : f ∈ Desingularization.LogRegularModels.spanIn S {x} ↔ ∃ s ∈ S, f = s * x := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨s, hs⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

theorem radical_singleton_subset_of_mem {S : Subalgebra k L} {x y : L} (hxy : x ∈ Desingularization.LogRegularModels.radical S {y}) : Desingularization.LogRegularModels.radical S {x} ⊆ Desingularization.LogRegularModels.radical S {y} := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨m, hm⟩ := hxy.2
  obtain ⟨s, hs, e1⟩ := mem_spanIn_singleton_iff.1 hn
  obtain ⟨t, ht, e2⟩ := mem_spanIn_singleton_iff.1 hm
  refine ⟨hf, n * m, mem_spanIn_singleton_iff.2 ⟨s ^ m * t, S.mul_mem (S.pow_mem hs m) ht, ?_⟩⟩
  rw [pow_mul, e1, mul_pow, e2]
  ring

theorem radical_singleton_eq_of_mem {S : Subalgebra k L} {x y : L} (hxy : x ∈ Desingularization.LogRegularModels.radical S {y}) (hyx : y ∈ Desingularization.LogRegularModels.radical S {x}) : Desingularization.LogRegularModels.radical S {x} = Desingularization.LogRegularModels.radical S {y} :=
  Set.Subset.antisymm (radical_singleton_subset_of_mem hxy) (radical_singleton_subset_of_mem hyx)

theorem prod_pow_eq_prod_pow_sub_mul_prod_pow {ι : Type*} (s : Finset ι) (f : ι → L) (p q : ι → ℕ) (h : ∀ i ∈ s, p i ≤ q i) :
    ∏ i ∈ s, f i ^ q i = (∏ i ∈ s, f i ^ (q i - p i)) * ∏ i ∈ s, f i ^ p i := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [pow_sub_mul_pow _ (h i hi)]

theorem closureIdeal_eq_spanIn_monomialBase (hS : SncLogCoordProperties k) {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hR : IsEssentiallyFiniteType R) (hsnc : IsSncLogCoord C)
    (hξ : ξ ∈ Desingularization.LogRegularModels.spec R) (A : Finset (Fin C.r)) (hA : ∀ i, i ∈ A ↔ (C.e i : K) ∈ Desingularization.LogRegularModels.nonUnits ξ)
    (hgen : Desingularization.LogRegularModels.nonUnits ξ = Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.nonUnits ξ ∩ Set.range fun i => (C.e i : K))) :
    closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R ((fun i => (C.e i : K)) '' ↑A ∪ C.y '' ↑(∅ : Finset (Fin C.c))) := by
  have hRξ : R ≤ ξ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hξ
  have he := (hS.mem C hR hsnc).1
  obtain ⟨ξ₀, hξ₀, hcl₀, -⟩ := hS.face C hR hsnc A ∅
  have hRξ₀ : R ≤ ξ₀ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hξ₀
  have hξ₀l : IsLocalSubalgebra ξ₀ := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hξ₀).1
  rw [← hcl₀]
  have h1 : closureIdeal ξ₀ R ⊆ closureIdeal ξ R := by
    rw [hcl₀]
    apply span_subset_closureIdeal hξ
    rintro _ (⟨i, hi, rfl⟩ | ⟨l, hl, -⟩)
    · exact (mem_closureIdeal_iff hRξ).2 ⟨(he i).1, (hA i).1 hi⟩
    · simp at hl
  have hle : ξ ≤ ξ₀ := le_of_closureIdeal_subset hξ hξ₀ h1
  refine (Set.Subset.antisymm h1 ?_).symm
  intro f hf
  obtain ⟨hfR, hfN⟩ := (mem_closureIdeal_iff hRξ).1 hf
  rw [hgen] at hfN
  have hset : Desingularization.LogRegularModels.nonUnits ξ ∩ Set.range (fun i => (C.e i : K)) ⊆ Desingularization.LogRegularModels.nonUnits ξ₀ := by
    rintro _ ⟨hN, i, rfl⟩
    have hmem : (C.e i : K) ∈ closureIdeal ξ₀ R := by
      rw [hcl₀]
      exact Submodule.subset_span (Or.inl ⟨i, (hA i).2 hN, rfl⟩)
    exact ((mem_closureIdeal_iff hRξ₀).1 hmem).2
  have hf0 : f ∈ Desingularization.LogRegularModels.nonUnits ξ₀ := span_subset_nonunits hξ₀l hset (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_span_of_le hle hfN)
  exact (mem_closureIdeal_iff hRξ₀).2 ⟨hfR, hf0⟩

theorem exists_isUnitIn_div_prod_monomialBase_pow (hS : SncLogCoordProperties k) {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hR : IsEssentiallyFiniteType R) (hsnc : IsSncLogCoord C)
    (hξ : ξ ∈ Desingularization.LogRegularModels.spec R) (A : Finset (Fin C.r)) (hA : ∀ i, i ∈ A ↔ (C.e i : K) ∈ Desingularization.LogRegularModels.nonUnits ξ)
    (hclA : closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R ((fun i => (C.e i : K)) '' ↑A ∪ C.y '' ↑(∅ : Finset (Fin C.c))))
    {φ : K} (hφR : φ ∈ R) (hφu : Desingularization.LogRegularModels.IsUnitIn ξ φ) (hπ : πR ⊆ Desingularization.LogRegularModels.radical R {φ})
    (hface : ∀ i, Desingularization.LogRegularModels.IsUnitIn ξ (C.e i) → ∀ ξ' ∈ Desingularization.LogRegularModels.spec R, ξ' ≤ ξ → ¬ Desingularization.LogRegularModels.IsUnitIn ξ' (C.e i) → ¬ Desingularization.LogRegularModels.IsUnitIn ξ' φ) :
    ∃ a : Fin C.r → ℕ, Desingularization.LogRegularModels.IsUnitIn R (φ / ∏ i, (C.e i : K) ^ a i) ∧ (∀ i ∈ A, a i = 0) ∧ (∀ i, i ∉ A → 0 < a i) := by
  have hRξ : R ≤ ξ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hξ
  have he := (hS.mem C hR hsnc).1
  obtain ⟨a, ha⟩ := hS.mono C hR hsnc φ hφR hφu.2.1 hπ
  have he0 : ∀ i, (C.e i : K) ≠ 0 := fun i => (C.e i).ne_zero
  have hE0 : (∏ i, (C.e i : K) ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (he0 i)
  have hφE : φ = (φ / ∏ i, (C.e i : K) ^ a i) * ∏ i, (C.e i : K) ^ a i := by
    field_simp
  have hEξ : Desingularization.LogRegularModels.IsUnitIn ξ (∏ i, (C.e i : K) ^ a i) := by
    refine isUnit_of_mul_isUnit ?_ (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hRξ ha)
    rw [mul_comm, ← hφE]
    exact hφu
  have h0 : ∀ i ∈ A, a i = 0 := by
    intro i hi
    by_contra hne
    have h1 := hEξ
    rw [Fintype.prod_eq_mul_prod_compl i] at h1
    have h2 : Desingularization.LogRegularModels.IsUnitIn ξ ((C.e i : K) ^ a i) :=
      Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.of_mul_left h1 (ξ.pow_mem (hRξ (he i).1) _)
        (ξ.prod_mem fun j _ => ξ.pow_mem (hRξ (he j).1) _)
    exact ((hA i).1 hi).2 (isUnit_of_pow (hRξ (he i).1) (by omega) h2)
  have hpos : ∀ l, l ∉ A → 0 < a l := by
    intro l hl
    by_contra hz
    have hz : a l = 0 := by omega
    obtain ⟨ξ', hξ', hcl', hu', -, -⟩ := hS.face C hR hsnc (insert l A) ∅
    have hRξ' : R ≤ ξ' := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hξ'
    have hle : ξ' ≤ ξ := by
      apply le_of_closureIdeal_subset hξ' hξ
      rw [hclA]
      apply span_subset_closureIdeal hξ'
      rintro _ (⟨i, hi, rfl⟩ | ⟨j, hj, -⟩)
      · rw [hcl']
        exact Submodule.subset_span (Or.inl ⟨i, Finset.mem_insert_of_mem hi, rfl⟩)
      · simp at hj
    have hnu : ¬ Desingularization.LogRegularModels.IsUnitIn ξ' (C.e l) := by
      have hmem : (C.e l : K) ∈ closureIdeal ξ' R := by
        rw [hcl']
        exact Submodule.subset_span (Or.inl ⟨l, Finset.mem_insert_self l A, rfl⟩)
      exact ((mem_closureIdeal_iff hRξ').1 hmem).2.2
    have hlu : Desingularization.LogRegularModels.IsUnitIn ξ (C.e l) := by
      by_contra hn
      exact hl ((hA l).2 ⟨hRξ (he l).1, hn⟩)
    apply hface l hlu ξ' hξ' hle hnu
    rw [hφE]
    refine Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hRξ' ha) (isUnit_prod _ _ fun j _ => ?_)
    by_cases hj : j ∈ insert l A
    · have haj : a j = 0 := by
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hz
        · exact h0 j hj
      rw [haj, pow_zero]
      exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_one _
    · exact isUnit_pow (hu' j hj) _
  exact ⟨a, ha, h0, hpos⟩

end Desingularization.SemistableReduction.SingularLocusIdeals.ConsequencesOfCut
