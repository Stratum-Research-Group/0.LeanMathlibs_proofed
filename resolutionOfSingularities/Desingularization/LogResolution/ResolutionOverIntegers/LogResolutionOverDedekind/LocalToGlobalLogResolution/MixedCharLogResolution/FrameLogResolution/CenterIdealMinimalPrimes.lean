import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ProjectiveChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryIdealNonUnits
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence

section
variable {B : Type*} [CommRing B] [IsLocalRing B] {ι : Type*} (f : ι → B) (hf : ∀ i, f i ∈ maximalIdeal B)
  (hli : LinearIndependent (ResidueField B) (fun i => (maximalIdeal B).toCotangent ⟨f i, hf i⟩))
include hli

theorem notMem_span_image_sup_maximalIdeal_sq {S : Set ι} {i : ι} (hi : i ∉ S) :
    f i ∉ Ideal.span (f '' S) ⊔ maximalIdeal B ^ 2 := by
  intro hmem
  obtain ⟨a, ha, m, hm, hsum⟩ := Submodule.mem_sup.1 hmem
  have hmM : m ∈ maximalIdeal B := Ideal.pow_le_self two_ne_zero hm
  set s' : Set (maximalIdeal B) := (fun j => (⟨f j, hf j⟩ : maximalIdeal B)) '' S
  have h1 : Submodule.map (maximalIdeal B).subtype (Submodule.span B s') = Ideal.span (f '' S) := by
    rw [Submodule.map_span, ← Set.image_comp]; rfl
  rw [← h1] at ha
  obtain ⟨y, hy, hya⟩ := Submodule.mem_map.mp ha
  have hfi : (⟨f i, hf i⟩ : maximalIdeal B) = y + ⟨m, hmM⟩ := by
    apply Subtype.ext
    show f i = (y : B) + m
    rw [← hsum, ← hya]; rfl
  have hm0 : (maximalIdeal B).toCotangent ⟨m, hmM⟩ = 0 := (Ideal.toCotangent_eq_zero _ _).2 hm
  have h2 : (maximalIdeal B).toCotangent ⟨f i, hf i⟩ ∈
      Submodule.span B ((maximalIdeal B).toCotangent '' s') := by
    rw [hfi, map_add, hm0, add_zero, ← Submodule.map_span]; exact Submodule.mem_map_of_mem hy
  rw [← Submodule.restrictScalars_span B (ResidueField B) Ideal.Quotient.mk_surjective,
    Submodule.restrictScalars_mem, ← Set.image_comp] at h2
  exact hli.notMem_span_image hi h2

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mul_mem_nonUnitsIn {O : Subalgebra k K} {s c : K} (hs : s ∈ nonUnitsIn O) (hc : c ∈ O) : s * c ∈ nonUnitsIn O := by
  refine ⟨Subalgebra.mul_mem _ hs.1 hc, fun hU => hs.2 ⟨hs.1, fun h0 => hU.2.1 (by rw [h0, zero_mul]), ?_⟩⟩
  have hc0 : c ≠ 0 := fun h0 => hU.2.1 (by rw [h0, mul_zero])
  have : s⁻¹ = c * (s * c)⁻¹ := by
    have hs0 : s ≠ 0 := fun h0 => hU.2.1 (by rw [h0, zero_mul])
    field_simp
  rw [this]; exact Subalgebra.mul_mem _ hc hU.2.2

theorem eq_of_isLocalizationOf_of_nonUnitsIn_iff {R O O' : Subalgebra k K} (hRO : R ≤ O) (hRO' : R ≤ O') (hl : IsLocalizationOf R O)
    (hl' : IsLocalizationOf R O') (h : ∀ f ∈ R, f ∈ nonUnitsIn O ↔ f ∈ nonUnitsIn O') : O = O' := by
  have key : ∀ {P P' : Subalgebra k K}, R ≤ P → R ≤ P' → IsLocalizationOf R P' → (∀ f ∈ R, f ∈ nonUnitsIn P → f ∈ nonUnitsIn P') →
      P' ≤ P := by
    intro P P' hRP hRP' hlP' himp x hx
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hlP'.2 x hx
    have hbP : IsUnitIn P b := by
      by_contra hn
      exact (himp b hb ⟨hRP hb, hn⟩).2 hbU
    rw [div_eq_mul_inv]; exact Subalgebra.mul_mem _ (hRP ha) hbP.2.2
  exact le_antisymm (key hRO' hRO hl fun f hf h' => (h f hf).2 h')
    (key hRO hRO' hl' fun f hf h' => (h f hf).1 h')

def centerIdeal (A O : Subalgebra k K) : Ideal A := Ideal.span {a : A | (a : K) ∈ nonUnitsIn O}

theorem mem_minimalPrimes_centerIdeal_sup (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) {A R O O' : Subalgebra k K} (hRA : R ∈ spec A) (hRO : R ≤ O) (hRO' : R ≤ O')
    {q : Ideal A} [hqp : q.IsPrime] (hq : ∀ a : A, a ∈ q ↔ ¬ IsUnitIn R a)
    (hmax : ∀ y ∈ nonUnitsIn R, ∃ u ∈ R, ∃ v ∈ R, ∃ s ∈ R, s ∈ nonUnitsIn O ∧ ∃ t ∈ R, t ∈ nonUnitsIn O' ∧ y = u * s + v * t) :
    q ∈ (centerIdeal A O ⊔ centerIdeal A O').minimalPrimes := by
  have hloc : IsLocalizationOf A R := ((hb.spec_iff).1 hRA).2
  have hAR : A ≤ R := hloc.1
  have hnq : ∀ (b : K) (hbA : b ∈ A), IsUnitIn R b → (⟨b, hbA⟩ : A) ∉ q := fun b hbA hbU hbq => (hq _).1 hbq hbU
  refine ⟨⟨hqp, sup_le ?_ ?_⟩, fun q' hq' hq'q => ?_⟩
  · rw [centerIdeal, Ideal.span_le]
    intro a ha
    refine (hq a).2 fun hU => ha.2 ⟨ha.1, hU.2.1, hRO hU.2.2⟩
  · rw [centerIdeal, Ideal.span_le]
    intro a ha
    refine (hq a).2 fun hU => ha.2 ⟨ha.1, hU.2.1, hRO' hU.2.2⟩
  obtain ⟨hq'p, hIq'⟩ := hq'
  have hO : ∀ a : A, (a : K) ∈ nonUnitsIn O → a ∈ q' := fun a ha => hIq' (Ideal.mem_sup_left (Ideal.subset_span ha))
  have hO' : ∀ a : A, (a : K) ∈ nonUnitsIn O' → a ∈ q' := fun a ha =>
    hIq' (Ideal.mem_sup_right (Ideal.subset_span ha))
  intro a haq
  have hy : (a : K) ∈ nonUnitsIn R := ⟨hAR a.2, (hq a).1 haq⟩
  obtain ⟨u, hu, v, hv, s, hs, hsO, t, ht, htO, hyeq⟩ := hmax _ hy
  obtain ⟨u1, hu1, u2, hu2, hu2U, rfl⟩ := hloc.2 u hu
  obtain ⟨v1, hv1, v2, hv2, hv2U, rfl⟩ := hloc.2 v hv
  obtain ⟨s1, hs1, s2, hs2, hs2U, rfl⟩ := hloc.2 s hs
  obtain ⟨t1, ht1, t2, ht2, ht2U, rfl⟩ := hloc.2 t ht
  have hs1O : (⟨s1, hs1⟩ : A) ∈ q' := by
    apply hO
    have : s1 = s1 / s2 * s2 := by field_simp [hs2U.2.1]
    show s1 ∈ nonUnitsIn O
    rw [this]; exact mul_mem_nonUnitsIn hsO (hRO (hAR hs2))
  have ht1O : (⟨t1, ht1⟩ : A) ∈ q' := by
    apply hO'
    have : t1 = t1 / t2 * t2 := by field_simp [ht2U.2.1]
    show t1 ∈ nonUnitsIn O'
    rw [this]; exact mul_mem_nonUnitsIn htO (hRO' (hAR ht2))
  have hden : (⟨u2, hu2⟩ * ⟨s2, hs2⟩ * ⟨v2, hv2⟩ * ⟨t2, ht2⟩ : A) ∉ q' := by
    intro h
    have h' := hq'q h
    rcases hqp.mem_or_mem h' with h1 | h1
    · rcases hqp.mem_or_mem h1 with h2 | h2
      · rcases hqp.mem_or_mem h2 with h3 | h3
        · exact hnq u2 hu2 hu2U h3
        · exact hnq s2 hs2 hs2U h3
      · exact hnq v2 hv2 hv2U h2
    · exact hnq t2 ht2 ht2U h1
  have hnum : a * (⟨u2, hu2⟩ * ⟨s2, hs2⟩ * ⟨v2, hv2⟩ * ⟨t2, ht2⟩) =
      ⟨u1, hu1⟩ * ⟨s1, hs1⟩ * ⟨v2, hv2⟩ * ⟨t2, ht2⟩ + ⟨v1, hv1⟩ * ⟨t1, ht1⟩ * ⟨u2, hu2⟩ * ⟨s2, hs2⟩ := by
    apply Subtype.ext
    show (a : K) * (u2 * s2 * v2 * t2) = u1 * s1 * v2 * t2 + v1 * t1 * u2 * s2
    rw [hyeq]
    field_simp [hu2U.2.1, hs2U.2.1, hv2U.2.1, ht2U.2.1]
  have hmem : a * (⟨u2, hu2⟩ * ⟨s2, hs2⟩ * ⟨v2, hv2⟩ * ⟨t2, ht2⟩) ∈ q' := by
    rw [hnum]
    refine q'.add_mem ?_ ?_
    · exact q'.mul_mem_right _ (q'.mul_mem_right _ (q'.mul_mem_left _ hs1O))
    · exact q'.mul_mem_right _ (q'.mul_mem_right _ (q'.mul_mem_left _ ht1O))
  exact (hq'p.mem_or_mem hmem).resolve_right hden

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence
