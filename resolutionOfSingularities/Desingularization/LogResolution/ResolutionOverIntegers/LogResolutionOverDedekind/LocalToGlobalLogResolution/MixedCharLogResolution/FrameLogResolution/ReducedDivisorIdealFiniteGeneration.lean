import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CenteredAwayChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CenteredAwayChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
universe u

section
variable {k : Type u} [CommRing k] [IsNoetherianRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem spanIn_subset_nonUnitsIn_of_isValuationSubalgebra {O R' : Subalgebra k K} (hO : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsValuationSubalgebra O) (hRO : R' ≤ O) {T : Set K}
    (hT : T ⊆ nonUnitsIn O) : spanIn R' T ⊆ nonUnitsIn O := by
  intro x hx
  have h1 : x ∈ spanIn O (nonUnitsIn O) := Submodule.span_mono hT (spanIn_mono_subalgebra hRO hx)
  rwa [(chartAxioms_of_isNoetherianRing k).nonU_add ((chartAxioms_of_isNoetherianRing k).val hO).1] at h1

theorem le_iff_of_mem_spec {A R' O : Subalgebra k K} (hR' : R' ∈ spec A) :
    R' ≤ O ↔ (A ≤ O ∧ ∀ a ∈ A, a ∈ nonUnitsIn O → a ∈ nonUnitsIn R') := by
  have hL := ((chartAxioms_of_isNoetherianRing k).spec_iff.1 hR').2
  constructor
  · intro h
    exact ⟨hL.1.trans h, fun a ha haO => ⟨hL.1 ha, fun hu => haO.2 ⟨haO.1, hu.2.1, h hu.2.2⟩⟩⟩
  · rintro ⟨hAO, hn⟩ x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hL.2 x hx
    have hbO : IsUnitIn O b := by
      by_contra hc
      exact (hn b hb ⟨hAO hb, hc⟩).2 hbu
    rw [div_eq_mul_inv]
    exact O.mul_mem (hAO ha) hbO.2.2

theorem exists_isUnitIn_mem_nonUnitsIn_of_finset {A R' : Subalgebra k K} (s : Finset (Subalgebra k K))
    (h : ∀ O ∈ s, A ≤ O ∧ ∃ c ∈ A, c ∈ nonUnitsIn O ∧ IsUnitIn R' c) :
    ∃ c ∈ A, IsUnitIn R' c ∧ ∀ O ∈ s, c ∈ nonUnitsIn O := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, A.one_mem, isUnitIn_one R', by simp⟩
  | insert O s hO ih =>
    obtain ⟨c, hc, hcu, hcs⟩ := ih (fun O' hO' => h O' (Finset.mem_insert_of_mem hO'))
    obtain ⟨hAO, c₁, hc₁, hc₁O, hc₁u⟩ := h O (Finset.mem_insert_self O s)
    refine ⟨c₁ * c, A.mul_mem hc₁ hc, isUnitIn_mul hc₁u hcu, fun O' hO' => ?_⟩
    rcases Finset.mem_insert.1 hO' with rfl | hO'
    · exact mul_mem_nonUnitsIn hc₁O (hAO hc)
    · rw [mul_comm]
      exact mul_mem_nonUnitsIn (hcs O' hO') ((h O' (Finset.mem_insert_of_mem hO')).1 hc₁)

end

theorem reducedDivisorIdealFinitelyGenerated (k : Type u) [CommRing k] [IsNoetherianRing k] : ReducedDivisorIdealFinitelyGenerated k := by
  intro K _ _ _ m D A hA hDf hDv
  classical
  haveI : IsNoetherianRing A := ((chartAxioms_of_isNoetherianRing k).chart hA).1
  have hUf : (⋃ i, D i).Finite := Set.finite_iUnion hDf
  have hval : ∀ O ∈ ⋃ i, D i, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsValuationSubalgebra O := by
    intro O hO
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hO
    exact (hDv i O hi).1
  let Os : Set (Subalgebra k K) := {O | O ∈ ⋃ i, D i ∧ A ≤ O}
  let I : Ideal A :=
    { carrier := {a | ∀ O ∈ Os, (a : K) ∈ nonUnitsIn O}
      add_mem' := fun {a b} ha hb O hO => by
        have h1 : ((a + b : A) : K) ∈ spanIn O (nonUnitsIn O) := by
          push_cast
          exact Submodule.add_mem _ (Submodule.subset_span (ha O hO)) (Submodule.subset_span (hb O hO))
        rwa [(chartAxioms_of_isNoetherianRing k).nonU_add ((chartAxioms_of_isNoetherianRing k).val (hval O hO.1)).1] at h1
      zero_mem' := fun O _ => by
        show ((0 : A) : K) ∈ nonUnitsIn O
        rw [ZeroMemClass.coe_zero]
        exact ⟨O.zero_mem, fun h => h.2.1 rfl⟩
      smul_mem' := fun c a ha O hO => by
        show ((c * a : A) : K) ∈ nonUnitsIn O
        push_cast
        rw [mul_comm]
        exact mul_mem_nonUnitsIn (ha O hO) (hO.2 c.2) }
  obtain ⟨T', hT'⟩ := (IsNoetherian.noetherian I : I.FG)
  refine ⟨Subtype.val '' (T' : Set A), T'.finite_toSet.image _, by rintro _ ⟨a, -, rfl⟩; exact a.2, ?_⟩
  have hTset : {r : A | (r : K) ∈ Subtype.val '' (T' : Set A)} = (T' : Set A) := by
    ext r
    constructor
    · rintro ⟨a, ha, hra⟩
      rwa [Subtype.val_injective hra] at ha
    · intro hr
      exact ⟨r, hr, rfl⟩
  have hGensNonUnits : ∀ t ∈ Subtype.val '' (T' : Set A), ∀ O ∈ Os, t ∈ nonUnitsIn O := by
    rintro _ ⟨a, ha, rfl⟩ O hO
    have : a ∈ I := hT' ▸ Ideal.subset_span ha
    exact this O hO
  intro R' hR'
  have hL := ((chartAxioms_of_isNoetherianRing k).spec_iff.1 hR').2
  show {f | f ∈ R' ∧ ∀ O ∈ ⋃ i, D i, R' ≤ O → f ∈ nonUnitsIn O} = spanIn R' _
  apply Set.Subset.antisymm
  · rintro f ⟨hfR, hf⟩
    obtain ⟨a, ha, b, hb, hbu, hfab⟩ := hL.2 f hfR
    have hbad : ∀ O ∈ hUf.toFinset.filter (fun O => A ≤ O ∧ ¬ R' ≤ O),
        A ≤ O ∧ ∃ c ∈ A, c ∈ nonUnitsIn O ∧ IsUnitIn R' c := by
      intro O hO
      rw [Finset.mem_filter] at hO
      obtain ⟨-, hAO, hnot⟩ := hO
      refine ⟨hAO, ?_⟩
      by_contra hc
      apply hnot
      rw [le_iff_of_mem_spec hR']
      exact ⟨hAO, fun c hc' hcO => ⟨hL.1 hc', fun hcu => hc ⟨c, hc', hcO, hcu⟩⟩⟩
    obtain ⟨c, hc, hcu, hcO⟩ := exists_isUnitIn_mem_nonUnitsIn_of_finset _ hbad
    have hcaI : (⟨c * a, A.mul_mem hc ha⟩ : A) ∈ I := by
      intro O hO
      show c * a ∈ nonUnitsIn O
      by_cases hRO : R' ≤ O
      · have hfO := hf O hO.1 hRO
        have hb0 : b ≠ 0 := hbu.2.1
        have e : c * a = f * (b * c) := by rw [hfab]; field_simp
        rw [e]
        exact mul_mem_nonUnitsIn hfO (O.mul_mem (hO.2 hb) (hO.2 hc))
      · exact mul_mem_nonUnitsIn (hcO O (Finset.mem_filter.2 ⟨hUf.mem_toFinset.2 hO.1, hO.2, hRO⟩)) (hO.2 ha)
    rw [← hT', ← hTset] at hcaI
    have h1 : ((⟨c * a, A.mul_mem hc ha⟩ : A) : K) ∈ spanIn A (Subtype.val '' (T' : Set A)) :=
      (coe_mem_spanIn_iff_mem_span A (by rintro _ ⟨x, -, rfl⟩; exact x.2) _).2 hcaI
    have h2 := spanIn_mono_subalgebra hL.1 h1
    have hcb : IsUnitIn R' (c * b) := isUnitIn_mul hcu hbu
    have e : f = (c * b)⁻¹ * (c * a) := by
      rw [hfab]
      have := hcu.2.1
      have := hbu.2.1
      field_simp
    have h3 := Submodule.smul_mem (Submodule.span R' (Subtype.val '' (T' : Set A)))
      (⟨(c * b)⁻¹, hcb.2.2⟩ : R') h2
    rw [Subalgebra.smul_def, smul_eq_mul] at h3
    rw [e]
    exact h3
  · intro x hx
    refine ⟨EtaleToricBoundary.spanIn_subset (fun t ht => hL.1 ?_) hx, fun O hO hRO => ?_⟩
    · obtain ⟨a, -, rfl⟩ := ht
      exact a.2
    · have hAO : A ≤ O := hL.1.trans hRO
      exact spanIn_subset_nonUnitsIn_of_isValuationSubalgebra (hval O hO) hRO (fun t ht => hGensNonUnits t ht O ⟨hO, hAO⟩) hx

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CenteredAwayChart
