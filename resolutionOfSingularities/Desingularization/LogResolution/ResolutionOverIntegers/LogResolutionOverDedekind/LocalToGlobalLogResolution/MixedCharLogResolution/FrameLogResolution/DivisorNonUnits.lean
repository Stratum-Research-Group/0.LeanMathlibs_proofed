import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SpanInRestrictDivisors
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨P, _, rfl⟩ := h
  exact le_localizationAt A P

theorem mem_nonUnitsIn_and_isUnitIn_of_mem_divisor {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {S : Finset (Fin m)}
    {A : Subalgebra k K} {u w ea : K} (hu : u ∈ A) (hw : w ∈ A) (hea : ea ∈ A)
    (hB : ∀ R' ∈ spec A, π R' = spanIn R' {ea} ∧ radicalIn R' (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R') = radicalIn R' {u * w})
    (hcomp : ∀ i, ∀ O ∈ D i, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O ∧ (1 : K) ∈ π O)
    (hdisj : ∀ i ∈ S, ∀ k, k ∉ S → Disjoint (D i) (D k))
    (hrest : ∀ R' ∈ spec A, radicalIn R' (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (⋃ k ∈ (Finset.univ \ S : Finset (Fin m)), D k) R') = radicalIn R' {w})
    {i : Fin m} (hi : i ∈ S) {O : Subalgebra k K} (hO : O ∈ D i) (hOs : O ∈ spec A) :
    u ∈ nonUnitsIn O ∧ IsUnitIn O w := by
  have hdvr := (hcomp i O hO).1
  have hv := mem_or_inv_mem_of_isDVRSubalgebra hdvr
  have hAO := le_of_mem_spec hOs
  have hgen : {f | ∃ a ∈ π O, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D O, f = a * b} ⊆ nonUnitsIn O := by
    rintro f ⟨a, ha, b, hb, rfl⟩
    rw [(hB O hOs).1] at ha
    have ha' : a ∈ O := spanIn_subset (Set.singleton_subset_iff.2 (hAO hea)) ha
    exact mul_mem_nonUnitsIn ha' (hb.2 O (Set.mem_iUnion.2 ⟨i, hO⟩) le_rfl)
  have hb1 : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D O ⊆ nonUnitsIn O := spanIn_subset_nonUnitsIn_of_le le_rfl hv hgen
  have hb2 : spanIn O (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D O) ⊆ nonUnitsIn O := spanIn_subset_nonUnitsIn_of_le le_rfl hv hb1
  have huwr : u * w ∈ radicalIn O (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D O) := by
    rw [(hB O hOs).2]
    exact ⟨mul_mem (hAO hu) (hAO hw), 1, by rw [pow_one]; exact Submodule.subset_span (Set.mem_singleton _)⟩
  obtain ⟨_, n, hn⟩ := huwr
  have huw : u * w ∈ nonUnitsIn O := mem_nonUnitsIn_of_pow_mem (mul_mem (hAO hu) (hAO hw)) (hb2 hn)
  have hIr : (1 : K) ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (⋃ k ∈ (Finset.univ \ S : Finset (Fin m)), D k) O := by
    refine ⟨one_mem _, fun O' hO' hle => False.elim ?_⟩
    obtain ⟨j, hj, hO'j⟩ := mem_biUnion_compl_iff.1 hO'
    have heq : O = O' := eq_of_le_of_isDVRSubalgebra hdvr (hcomp j O' hO'j).1 hle
    exact Set.disjoint_left.1 (hdisj i hi j hj) hO (heq ▸ hO'j)
  have h1 : (1 : K) ∈ radicalIn O {w} := by
    rw [← hrest O hOs]
    exact ⟨one_mem _, 1, by rw [pow_one]; exact Submodule.subset_span hIr⟩
  obtain ⟨_, n', hn'⟩ := h1
  rw [one_pow] at hn'
  obtain ⟨a, ha, he⟩ := mem_spanIn_singleton_iff.1 hn'
  have hw0 : w ≠ 0 := fun h0 => by rw [h0, mul_zero] at he; exact one_ne_zero he
  have hwU : IsUnitIn O w := ⟨hAO hw, hw0, by rw [show w⁻¹ = a by field_simp; rw [mul_comm]; exact he]; exact ha⟩
  exact ⟨⟨hAO hu, fun hu' => huw.2 (isUnitIn_mul hu' hwU)⟩, hwU⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart
