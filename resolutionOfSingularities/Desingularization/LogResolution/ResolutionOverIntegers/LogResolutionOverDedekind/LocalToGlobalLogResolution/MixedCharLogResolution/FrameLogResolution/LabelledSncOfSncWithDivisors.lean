import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.TraceGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LabelledSncCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable {k KH : Type u} [CommRing k] [Field KH] [Algebra k KH]

set_option maxHeartbeats 1000000 in
theorem exists_isLabelledSncCoordinates_of_isSncWithDivisors (T : Subalgebra k KH) [IsLocalRing T] [IsNoetherianRing T] {m : ℕ} (πI : IdealSheaf k KH)
    (tr : Fin m → Set (Subalgebra k KH)) (hdvr : ∀ i, ∀ S ∈ tr i, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra S) (πT : T) (fT : Fin m → T)
    (hsnc : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors πI tr T) (hπI : πI T = spanIn T {(πT : KH)}) (hπ0 : πT ≠ 0) (hf0 : ∀ i, fT i ≠ 0)
    (hG : HasTraceGeometry T tr πT fT) :
    ∃ (r : ℕ) (e : Fin r → T) (τ : Fin r → Option (Fin m)), IsLabelledSncCoordinates T πT fT e τ := by
  classical
  obtain ⟨⟨C, hC⟩, hsub⟩ := hsnc
  have hC' : IsPositiveOrthant C := hC
  have hxm := MonomialDegreeIdeal.boundaryEquation_mem C hC'
  have hf := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal.maximalIdealGenerators_mem_maximalIdeal C hC'
  have hspan := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal.span_maximalIdealGenerators C hC'
  have hreg : IsRegularLocalRing T := MonomialDegreeIdeal.isRegularLocalRing _ hf hspan C.dim
  let e : Fin C.r → T := fun l => MonomialDegreeIdeal.maximalIdealGenerators C hxm (Sum.inl l)
  have he : ∀ l, (e l : KH) = C.boundaryEquation l := fun l => rfl
  have hrsp : IsPartOfRegularSystemOfParameters T e := by
    refine ⟨C.c, fun j => MonomialDegreeIdeal.maximalIdealGenerators C hxm (Sum.inr j), ?_, C.dim.symm⟩
    rw [RegularParameterSystemExtension.range_append, ← hspan]
    congr 1
    show _ = Set.range (Sum.elim _ _)
    rw [Set.Sum.elim_range]
    rfl
  have hne : ∀ l, e l ≠ 0 := fun l => DivisibilityBound.ne_zero_of_isPartOfRegularSystemOfParameters e hrsp l
  have hem : ∀ l, e l ∈ maximalIdeal T := fun l => DivisibilityBound.mem_maximalIdeal_of_isPartOfRegularSystemOfParameters e hrsp l
  have hpI : ∀ l, (Ideal.span {e l}).IsPrime := by
    intro l
    have h := MonomialDegreeIdeal.isPrime_span_image_comp_inl _ hf hspan C.dim {l}
    rwa [Set.image_singleton] at h
  have hpr : ∀ l, Prime (e l) := fun l => (Ideal.span_singleton_prime (hne l)).1 (hpI l)
  have hnd : ∀ a b, a ≠ b → ¬ e a ∣ e b := fun a b hab => UnitMultipleCoordinates.not_dvd_of_isPartOfRegularSystemOfParameters e hrsp hab
  obtain ⟨hI0, hIx⟩ := exists_ne_zero_mem_allDivisorsIdeal_and_dvd πI tr C hC' πT hπI e he hpr
  let Cen : Fin C.r → Fin m → Prop := fun l i => ∃ S ∈ tr i, T ≤ S ∧ ∀ t : T, ((t : KH) ∈ nonUnitsIn S ↔ e l ∣ t)
  have hex : ∀ l, ¬ e l ∣ πT → ∃ i, Cen l i := fun l hl =>
    exists_mem_trace_nonUnitsIn_iff_dvd tr hdvr hsub (hpI l) (hem l) (hIx l hl) hI0
  let τ : Fin C.r → Option (Fin m) := fun l =>
    if e l ∣ πT then none else if h : ∃ i, Cen l i then some h.choose else none
  have hτnone : ∀ l, τ l = none → e l ∣ πT := by
    intro l hl
    by_contra hn
    have h := hex l hn
    simp only [τ, if_neg hn, dif_pos h] at hl
    exact Option.some_ne_none _ hl
  have hτsome : ∀ l i, τ l = some i → ¬ e l ∣ πT ∧ Cen l i := by
    intro l i hl
    by_cases h1 : e l ∣ πT
    · simp only [τ, if_pos h1] at hl
      exact absurd hl (Option.some_ne_none _).symm
    · by_cases h2 : ∃ i, Cen l i
      · simp only [τ, if_neg h1, dif_pos h2] at hl
        exact ⟨h1, Option.some_injective _ hl ▸ h2.choose_spec⟩
      · simp only [τ, if_neg h1, dif_neg h2] at hl
        exact absurd hl (Option.some_ne_none _).symm
  have hBπ : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors πI tr T ⊆ radicalIn T {(πT : KH)} := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors idealMul
    apply spanIn_subset_radicalIn_of_mem_radical
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [hπI] at ha
    have ha' : a ∈ spanIn T (Subtype.val '' ({πT} : Set T)) := by rw [Set.image_singleton]; exact ha
    obtain ⟨z, hz, rfl⟩ := (MonomialDegreeIdeal.mem_spanIn_iff (k := k) _ a).1 ha'
    refine ⟨z * ⟨b, hb.1⟩, rfl, Ideal.le_radical (Ideal.mul_mem_right _ _ hz)⟩
  obtain ⟨cπ, naπ, hπeq⟩ := exists_unit_mul_prod_pow_eq_of_subset_radicalIn C hC' e he πT hπ0 hBπ
  have hBf : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors πI tr T ⊆ radicalIn T {(fT i : KH)} := by
    intro i
    unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors idealMul
    apply spanIn_subset_radicalIn_of_mem_radical
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [hπI] at ha
    have ha' : a ∈ spanIn T (Subtype.val '' ({πT} : Set T)) := by rw [Set.image_singleton]; exact ha
    obtain ⟨z, hz, rfl⟩ := (MonomialDegreeIdeal.mem_spanIn_iff (k := k) _ a).1 ha'
    refine ⟨z * ⟨b, hb.1⟩, rfl, ?_⟩
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hfP, hP⟩
    have hfiP : fT i ∈ P := hfP (Ideal.mem_span_singleton_self _)
    rcases (hG i).1 P hP hfiP with hπP | ⟨S, hS, hTS, hSP⟩
    · exact Ideal.mul_mem_right _ _ ((Ideal.span_singleton_le_iff_mem _).2 hπP hz)
    · exact Ideal.mul_mem_left _ _ (hSP _ (hb.2 S (Set.mem_iUnion.2 ⟨i, hS⟩) hTS))
  choose cf naf hfeq using fun i => exists_unit_mul_prod_pow_eq_of_subset_radicalIn C hC' e he (fT i) (hf0 i) (hBf i)
  refine ⟨C.r, e, τ, hreg, hrsp, ?_, hπ0, hτnone, ?_, fun i => ⟨hf0 i, ?_, ?_⟩⟩
  · intro l l' i hl hl'
    obtain ⟨-, S, hS, hTS, hcS⟩ := hτsome l i hl
    obtain ⟨-, S', hS', hTS', hcS'⟩ := hτsome l' i hl'
    have hSS : S = S' := hsub i ⟨hS, hTS⟩ ⟨hS', hTS'⟩
    have h1 : ((e l' : T) : KH) ∈ nonUnitsIn S := by rw [hSS]; exact (hcS' _).2 dvd_rfl
    by_contra hll
    exact hnd l l' hll ((hcS _).1 h1)
  · rw [hπeq]
    apply prod_mem_radical_span_unit_mul_prod_pow
    intro l hl
    have hln : τ l ≠ none := fun h => hl (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hln
    by_contra h0
    exact (hτsome l i hi).1 (hπeq ▸ dvd_unit_mul_prod_pow_of_ne_zero e cπ naπ h0)
  · rw [hfeq i]
    apply prod_mem_radical_span_unit_mul_prod_pow
    intro l hl
    have hln : τ l ≠ none := fun h => hl (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl h⟩)
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hln
    have hji : j ≠ i := fun h => hl (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (h ▸ hj)⟩)
    by_contra h0
    obtain ⟨-, S, hS, hTS, hcS⟩ := hτsome l j hj
    have hd : e l ∣ fT i := hfeq i ▸ dvd_unit_mul_prod_pow_of_ne_zero e (cf i) (naf i) h0
    exact hji (((hG i).2.1 j S hS hTS).1 ((hcS _).2 hd))
  · intro l hl
    obtain ⟨-, S, hS, hTS, hcS⟩ := hτsome l i hl
    refine ⟨(hcS _).1 (((hG i).2.1 i S hS hTS).2 rfl), ?_⟩
    rintro ⟨d, hd⟩
    apply (hG i).2.2 S hS hTS (e l : KH) ((hcS _).2 dvd_rfl) ((e l * d : T) : KH) ((hcS _).2 (dvd_mul_right _ _))
    rw [hd]
    push_cast
    ring

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LabelledSncCoordinates
