import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionDomination
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionNormalizedBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_normalization_iff (hB : ChartAxioms k) [FaithfulSMul k K] {A : Subalgebra k K} {x : K} :
    x ∈ normalization A ↔ ∀ O, IsValuationSubalgebra O → A ≤ O → x ∈ O := by
  constructor
  · intro hx O hO hAO
    have hle : normalization A ≤ O :=
      Algebra.adjoin_le (fun y hy => hB.normal_val.1 hy O hO hAO)
    exact hle hx
  · intro h
    exact Algebra.subset_adjoin (hB.normal_val.2 h)

theorem normalization_le_iff (hB : ChartAxioms k) [FaithfulSMul k K] {A O : Subalgebra k K} (hO : IsValuationSubalgebra O) :
    normalization A ≤ O ↔ A ≤ O :=
  ⟨fun h => (le_normalization A).trans h, fun h _ hx => (mem_normalization_iff hB).1 hx O hO h⟩

theorem normalization_congr (hB : ChartAxioms k) [FaithfulSMul k K] {A B : Subalgebra k K}
    (h : ∀ O, IsValuationSubalgebra O → (A ≤ O ↔ B ≤ O)) : normalization A = normalization B := by
  ext x
  rw [mem_normalization_iff hB, mem_normalization_iff hB]
  exact forall_congr' fun O => forall_congr' fun hO => by rw [h O hO]

theorem mem_spanIn_of_le {R R' : Subalgebra k K} (hle : R ≤ R') {S : Set K} {x : K} (hx : x ∈ spanIn R S) :
    x ∈ spanIn R' S := by
  have hx' : x ∈ Submodule.span R S := hx
  show x ∈ Submodule.span R' S
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
      have hr : r • a = (⟨(r : K), hle r.2⟩ : R') • a := rfl
      rw [hr]
      exact Submodule.smul_mem _ _ ha

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (hle : R ≤ R') (S : Set K) :
    spanIn R' (spanIn R S) = spanIn R' S := by
  apply Set.Subset.antisymm
  · intro x hx
    have hx' : x ∈ Submodule.span R' (spanIn R S) := hx
    have hsub : Submodule.span R' (spanIn R S) ≤ Submodule.span R' S :=
      Submodule.span_le.2 (fun y hy => mem_spanIn_of_le hle hy)
    exact hsub hx'
  · intro x hx
    have hx' : x ∈ Submodule.span R' S := hx
    exact Submodule.span_mono
      (fun y hy => (Submodule.subset_span hy : y ∈ Submodule.span R S)) hx'
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem isValuationSubalgebra_comapBase {O : Subalgebra k K'} (hO : IsValuationSubalgebra O) : IsValuationSubalgebra (comapBase (K := K) O) := by
  intro x
  rcases hO (algebraMap K K' x) with h | h
  · exact Or.inl h
  · right
    show algebraMap K K' x⁻¹ ∈ O
    rw [map_inv₀]
    exact h

theorem mapToExtensionField_le_iff {A : Subalgebra k K} {O : Subalgebra k K'} : mapToExtensionField (K' := K') A ≤ O ↔ A ≤ comapBase O :=
  Subalgebra.map_le

theorem adjoinElement_le_iff {A : Subalgebra k K} {μ : K'} {O : Subalgebra k K'} :
    adjoinElement A μ ≤ O ↔ A ≤ comapBase O ∧ μ ∈ O := by
  unfold adjoinElement
  rw [Algebra.adjoin_le_iff, Set.union_subset_iff, Set.singleton_subset_iff, SetLike.coe_subset_coe,
    mapToExtensionField_le_iff, SetLike.mem_coe]

theorem normalizedBlowupChart_toricExtensionChart (hB : ChartAxioms k) [FaithfulSMul k K] [FaithfulSMul k K'] (A : Subalgebra k K) (T S : Set K) (t : K)
    (c₀ : ℕ) (μ : K') :
    normalizedBlowupChart (toricExtensionChart A S c₀ μ) (algebraMap K K' '' T) (algebraMap K K' t) = toricExtensionChart (normalizedBlowupChart A T t) S c₀ μ := by
  unfold normalizedBlowupChart toricExtensionChart
  apply normalization_congr hB
  intro O hO
  rw [Algebra.adjoin_le_iff, Algebra.adjoin_le_iff, Set.union_subset_iff, Set.union_subset_iff,
    SetLike.coe_subset_coe, SetLike.coe_subset_coe, normalization_le_iff hB hO, Algebra.adjoin_le_iff,
    Set.union_subset_iff, SetLike.coe_subset_coe, adjoinElement_le_iff, adjoinElement_le_iff,
    normalization_le_iff hB (isValuationSubalgebra_comapBase hO), Algebra.adjoin_le_iff, Set.union_subset_iff,
    SetLike.coe_subset_coe]
  have himg : ((fun f => f / algebraMap K K' t) '' (algebraMap K K' '' T) ⊆ (O : Set K')) ↔
      ((fun f => f / t) '' T ⊆ (comapBase (K := K) O : Set K)) := by
    constructor
    · rintro h _ ⟨f, hf, rfl⟩
      show algebraMap K K' (f / t) ∈ O
      rw [map_div₀]
      exact h ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    · rintro h _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      have hm := h ⟨f, hf, rfl⟩
      show algebraMap K K' f / algebraMap K K' t ∈ O
      rw [← map_div₀]
      exact hm
  rw [himg]
  tauto
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionNormalizedBlowup
