import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FaceBasisMonomialsPrime
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceLogCoordinates

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_spanIn_of_mem {R : Subalgebra k K} {S : Set K} {x : K} (h : x ∈ S) : x ∈ spanIn R S :=
  Submodule.subset_span h

theorem isUnitIn_of_le {R O : Subalgebra k K} (h : R ≤ O) {x : K} (hx : IsUnitIn R x) : IsUnitIn O x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem prod_mem_nonUnitsIn_of_mem {O : Subalgebra k K} {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → K}
    (hf : ∀ i ∈ s, f i ∈ O) {i : ι} (hi : i ∈ s) (h : f i ∈ nonUnitsIn O) : ∏ j ∈ s, f j ∈ nonUnitsIn O := by
  rw [← Finset.mul_prod_erase s f hi, mul_comm]
  exact mul_mem_nonUnitsIn (Subalgebra.prod_mem _ fun j hj => hf j (Finset.mem_of_mem_erase hj)) h

variable [IsNoetherianRing k] [FaithfulSMul k K]

theorem spanIn_boundaryIdealWithDivisors_subset_nonUnitsIn {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {u O : Subalgebra k K}
    (hπ : π u ⊆ u) (hO : IsLocalSubalgebra O) (huO : u ≤ O) (hOD : O ∈ ⋃ j, D j) :
    spanIn u (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D u) ⊆ nonUnitsIn O := by
  apply spanIn_subset_nonUnitsIn huO hO
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors
  apply spanIn_subset_nonUnitsIn huO hO
  rintro f ⟨a, ha, b, hb, rfl⟩
  have hb' : b ∈ u ∧ ∀ O ∈ ⋃ i, D i, u ≤ O → b ∈ nonUnitsIn O := hb
  exact mul_mem_nonUnitsIn (huO (hπ ha)) (hb'.2 O hOD huO)

theorem boundaryEquation_mem_nonUnitsIn_of_divisor {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {u : Subalgebra k K} (hpt : IsChartPoint u)
    (C : LogCoordinates u (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D u)) (hCQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) {w : K} (hw : IsUnitIn u w)
    (hπ : π u = spanIn u {w}) (hDl : ∀ j, ∀ O ∈ D j, IsLocalSubalgebra O) :
    (∀ j, ∀ O ∈ D j, u ≤ O → ∃ i, C.boundaryEquation i ∈ nonUnitsIn O) ∧
    ∀ i, ∃ j, ∃ O ∈ D j, u ≤ O ∧ C.boundaryEquation i ∈ nonUnitsIn O ∧ ∀ i', i' ≠ i → IsUnitIn O (C.boundaryEquation i') := by
  have hS : IsPositiveOrthant C := hCQ
  have hxu : ∀ i, C.boundaryEquation i ∈ u := fun i => (boundaryEquation_mem_nonUnitsIn hpt C hS i).1
  have hπu : π u ⊆ u := by rw [hπ]; exact spanIn_singleton_subset hw.1
  have hrad := radicalIn_eq_radicalIn_prod_boundaryEquation C hCQ hxu
  have hB : ∀ j, ∀ O ∈ D j, u ≤ O → ∃ i, C.boundaryEquation i ∈ nonUnitsIn O := by
    intro j O hO huO
    have h1 : ∏ i, C.boundaryEquation i ∈ radicalIn u (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D u) := by
      rw [hrad]; exact ⟨Subalgebra.prod_mem _ fun i _ => hxu i, 1, by rw [pow_one]; exact mem_spanIn_singleton_self _⟩
    obtain ⟨-, N, hN⟩ := h1
    have h2 := spanIn_boundaryIdealWithDivisors_subset_nonUnitsIn hπu (hDl j O hO) huO (Set.mem_iUnion.2 ⟨j, hO⟩) hN
    have h3 := mem_nonUnitsIn_of_pow_mem (Subalgebra.prod_mem _ fun i _ => huO (hxu i)) h2
    obtain ⟨i, -, hi⟩ := exists_mem_nonUnitsIn_of_prod_mem Finset.univ C.boundaryEquation (fun i _ => huO (hxu i)) h3
    exact ⟨i, hi⟩
  refine ⟨hB, fun i => ?_⟩
  by_contra hno
  push Not at hno
  have hgu : ∏ i' ∈ Finset.univ.erase i, C.boundaryEquation i' ∈ u := Subalgebra.prod_mem _ fun i' _ => hxu i'
  have hg : ∏ i' ∈ Finset.univ.erase i, C.boundaryEquation i' ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D u := by
    refine ⟨hgu, fun O hO huO => ?_⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hO
    obtain ⟨i'', hi''⟩ := hB j O hj huO
    by_cases hii : i'' = i
    · subst hii
      obtain ⟨i', hi', hnu⟩ := hno j O hj huO hi''
      exact prod_mem_nonUnitsIn_of_mem (fun l _ => huO (hxu l)) (Finset.mem_erase.2 ⟨hi', Finset.mem_univ _⟩)
        ⟨huO (hxu i'), hnu⟩
    · exact prod_mem_nonUnitsIn_of_mem (fun l _ => huO (hxu l)) (Finset.mem_erase.2 ⟨hii, Finset.mem_univ _⟩) hi''
  have hwπ : w ∈ π u := by rw [hπ]; exact mem_spanIn_singleton_self w
  have h1 : w * ∏ i' ∈ Finset.univ.erase i, C.boundaryEquation i' ∈ radicalIn u (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D u) := by
    refine ⟨u.mul_mem hw.1 hgu, 1, ?_⟩
    rw [pow_one]
    exact mem_spanIn_of_mem (mem_spanIn_of_mem ⟨w, hwπ, _, hg, rfl⟩)
  rw [hrad] at h1
  obtain ⟨hmem, N, hN⟩ := h1
  have hxi := isPrimeElementIn_boundaryEquation hpt C hS i
  have hxn := boundaryEquation_mem_nonUnitsIn hpt C hS i
  have h2 : (w * ∏ i' ∈ Finset.univ.erase i, C.boundaryEquation i') ^ N ∈ spanIn u {C.boundaryEquation i} := by
    obtain ⟨c, hc, e1⟩ := mem_spanIn_singleton_iff.1 hN
    refine mem_spanIn_singleton_iff.2 ⟨c * ∏ i' ∈ Finset.univ.erase i, C.boundaryEquation i', u.mul_mem hc hgu, ?_⟩
    rw [e1, ← Finset.mul_prod_erase Finset.univ C.boundaryEquation (Finset.mem_univ i)]
    ring
  have h3 := mem_spanIn_singleton_of_pow_mem hxi hxn hmem N h2
  rcases hxi _ _ hw.1 hgu h3 with h4 | h4
  · exact notMem_spanIn_of_isUnitIn hxn hw h4
  · exact prod_notMem_spanIn_singleton hxi hxn _ C.boundaryEquation (fun l _ => hxu l)
      (fun l hl => boundaryEquation_notMem_spanIn hpt C hS (Finset.ne_of_mem_erase hl)) h4

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceLogCoordinates
