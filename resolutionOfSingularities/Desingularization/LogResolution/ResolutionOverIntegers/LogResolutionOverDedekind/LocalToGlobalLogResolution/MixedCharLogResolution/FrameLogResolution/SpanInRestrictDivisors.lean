import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NonUnitsContraction
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_subset {R : Subalgebra k K} {X : Set K} (hX : X ⊆ R) : spanIn R X ⊆ R := by
  intro f hf
  change f ∈ Submodule.span R X at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hX hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact mul_mem a.2 hx

theorem spanIn_subset_nonUnitsIn_of_le {R O : Subalgebra k K} (hRO : R ≤ O) (hv : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) {X : Set K}
    (hX : X ⊆ nonUnitsIn O) : spanIn R X ⊆ nonUnitsIn O := by
  intro f hf
  change f ∈ Submodule.span R X at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hX hx
  | zero => exact ⟨zero_mem _, fun h => h.2.1 rfl⟩
  | add x y _ _ hx hy => exact add_mem_nonUnitsIn hv hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact mul_mem_nonUnitsIn (hRO a.2) hx

def MemIdealCoe {R : Subalgebra k K} (q : Ideal R) (x : K) : Prop := ∃ h : x ∈ R, (⟨x, h⟩ : R) ∈ q

theorem memIdealCoe_of_mem_spanIn {R : Subalgebra k K} (q : Ideal R) {X : Set K} (hX : ∀ x ∈ X, MemIdealCoe q x) :
    ∀ y ∈ spanIn R X, MemIdealCoe q y := by
  intro f hf
  change f ∈ Submodule.span R X at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hX x hx
  | zero => exact ⟨zero_mem _, q.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    exact ⟨add_mem hx1 hy1, q.add_mem hx2 hy2⟩
  | smul a x _ hx =>
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨by rw [Subalgebra.smul_def]; exact mul_mem a.2 hx1, ?_⟩
    exact q.mul_mem_left a hx2

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {x y : K} : y ∈ spanIn R {x} ↔ ∃ a ∈ R, y = a * x := by
  change y ∈ Submodule.span R {x} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

theorem mem_iUnion_restrictDivisors_iff {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {S : Finset (Fin m)} {O : Subalgebra k K} :
    O ∈ ⋃ i, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors D S i ↔ ∃ i ∈ S, O ∈ D i := by
  simp only [Set.mem_iUnion, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors]
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : i ∈ S
    · rw [if_pos h] at hi
      exact ⟨i, h, hi⟩
    · rw [if_neg h] at hi
      exact absurd hi (Set.notMem_empty _)
  · rintro ⟨i, h, hi⟩
    exact ⟨i, by rw [if_pos h]; exact hi⟩

theorem mem_biUnion_compl_iff {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {S : Finset (Fin m)} {O : Subalgebra k K} :
    O ∈ ⋃ j ∈ (Finset.univ \ S : Finset (Fin m)), D j ↔ ∃ j, j ∉ S ∧ O ∈ D j := by
  simp [Finset.mem_sdiff]

end
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart
