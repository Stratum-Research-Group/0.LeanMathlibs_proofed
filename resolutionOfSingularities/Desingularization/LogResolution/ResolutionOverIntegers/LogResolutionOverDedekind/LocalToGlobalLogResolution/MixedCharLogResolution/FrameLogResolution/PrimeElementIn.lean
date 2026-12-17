import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SpanInSingletonNonUnits
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K}

def IsPrimeElementIn (R : Subalgebra k K) (x : K) : Prop :=
  ∀ a b : K, a ∈ R → b ∈ R → a * b ∈ spanIn R {x} → a ∈ spanIn R {x} ∨ b ∈ spanIn R {x}

theorem one_notMem_spanIn_singleton {x : K} (hx : x ∈ nonUnitsIn R) : (1 : K) ∉ spanIn R {x} := by
  intro h
  obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 h
  have hx0 : x ≠ 0 := by rintro rfl; rw [mul_zero] at e; exact one_ne_zero e
  have er : r = x⁻¹ := eq_inv_of_mul_eq_one_left e.symm
  exact hx.2 ⟨hx.1, hx0, er ▸ hr⟩

theorem mem_spanIn_singleton_of_pow_mem {x : K} (hpr : IsPrimeElementIn R x) (hx : x ∈ nonUnitsIn R) {a : K} (ha : a ∈ R) :
    ∀ n : ℕ, a ^ n ∈ spanIn R {x} → a ∈ spanIn R {x}
  | 0, h => absurd (by simpa using h) (one_notMem_spanIn_singleton hx)
  | n + 1, h => by
    rw [pow_succ] at h
    rcases hpr _ _ (R.pow_mem ha n) ha h with h1 | h1
    · exact mem_spanIn_singleton_of_pow_mem hpr hx ha n h1
    · exact h1

theorem prod_notMem_spanIn_singleton {x : K} (hpr : IsPrimeElementIn R x) (hx : x ∈ nonUnitsIn R) {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, f i ∈ R) (hn : ∀ i ∈ s, f i ∉ spanIn R {x}) : ∏ i ∈ s, f i ∉ spanIn R {x} := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one_notMem_spanIn_singleton hx
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro h
    rcases hpr _ _ (hf a (Finset.mem_insert_self a s)) (Subalgebra.prod_mem _ fun i hi =>
      hf i (Finset.mem_insert_of_mem hi)) h with h1 | h1
    · exact hn a (Finset.mem_insert_self a s) h1
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hn i (Finset.mem_insert_of_mem hi)) h1

theorem pow_card_mem_spanIn_prod {ι : Type*} (s : Finset ι) (f : ι → K) {w : K} (hw : w ∈ R)
    (h : ∀ i ∈ s, w ∈ spanIn R {f i}) : w ^ s.card ∈ spanIn R {∏ i ∈ s, f i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.card_empty, pow_zero, Finset.prod_empty]; exact mem_spanIn_singleton_self 1
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ]
    obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨r', hr', e'⟩ := mem_spanIn_singleton_iff.1 (h a (Finset.mem_insert_self a s))
    refine mem_spanIn_singleton_iff.2 ⟨r * r', R.mul_mem hr hr', ?_⟩
    rw [e, e']; ring

end

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
variable {R : Subalgebra k K} {πR : Set K}

theorem spanIn_boundaryEquation_eq (C : LogCoordinates R πR) (hS : IsPositiveOrthant C) (i : Fin C.r) :
    spanIn R {C.boundaryEquation i} = spanIn R (Subtype.val '' ({MonomialDegreeIdeal.maximalIdealGenerators C (MonomialDegreeIdeal.boundaryEquation_mem C hS) (Sum.inl i)} : Set R)) := by
  rw [Set.image_singleton]; rfl

theorem isPrimeElementIn_boundaryEquation (hpt : IsChartPoint R) (C : LogCoordinates R πR) (hS : IsPositiveOrthant C) (i : Fin C.r) : IsPrimeElementIn R (C.boundaryEquation i) := by
  intro a b ha hb h
  haveI := MonomialDegreeIdeal.isLocalRing_of_isChartPoint hpt
  haveI := MonomialDegreeIdeal.isNoetherianRing_of_isChartPoint hpt
  have hp := MonomialDegreeIdeal.isPrime_span_image_comp_inl (MonomialDegreeIdeal.maximalIdealGenerators C (MonomialDegreeIdeal.boundaryEquation_mem C hS)) (MonomialDegreeIdeal.maximalIdealGenerators_mem_maximalIdeal C hS)
    (MonomialDegreeIdeal.span_maximalIdealGenerators C hS) C.dim {i}
  rw [Set.image_singleton] at hp
  rw [spanIn_boundaryEquation_eq C hS i] at h ⊢
  have h' := (MonomialDegreeIdeal.coe_mem_spanIn_iff _ (⟨a, ha⟩ * ⟨b, hb⟩ : R)).1 h
  rcases hp.mem_or_mem h' with h1 | h1
  · exact Or.inl ((MonomialDegreeIdeal.coe_mem_spanIn_iff _ ⟨a, ha⟩).2 h1)
  · exact Or.inr ((MonomialDegreeIdeal.coe_mem_spanIn_iff _ ⟨b, hb⟩).2 h1)

theorem boundaryEquation_notMem_spanIn (hpt : IsChartPoint R) (C : LogCoordinates R πR) (hS : IsPositiveOrthant C) {i l : Fin C.r} (hil : l ≠ i) :
    C.boundaryEquation l ∉ spanIn R {C.boundaryEquation i} := by
  haveI := MonomialDegreeIdeal.isLocalRing_of_isChartPoint hpt
  haveI := MonomialDegreeIdeal.isNoetherianRing_of_isChartPoint hpt
  have h := MonomialDegreeIdeal.notMem_span_image_comp_inl (MonomialDegreeIdeal.maximalIdealGenerators C (MonomialDegreeIdeal.boundaryEquation_mem C hS)) (MonomialDegreeIdeal.maximalIdealGenerators_mem_maximalIdeal C hS)
    (MonomialDegreeIdeal.span_maximalIdealGenerators C hS) C.dim (S := {i}) (i := l) (by simpa using hil)
  rw [Set.image_singleton] at h
  rw [spanIn_boundaryEquation_eq C hS i]
  intro hm
  exact h ((MonomialDegreeIdeal.coe_mem_spanIn_iff _ (MonomialDegreeIdeal.maximalIdealGenerators C (MonomialDegreeIdeal.boundaryEquation_mem C hS) (Sum.inl l))).1 hm)

theorem boundaryEquation_mem_nonUnitsIn (hpt : IsChartPoint R) (C : LogCoordinates R πR) (hS : IsPositiveOrthant C) (i : Fin C.r) : C.boundaryEquation i ∈ nonUnitsIn R := by
  haveI := MonomialDegreeIdeal.isLocalRing_of_isChartPoint hpt
  have h := MonomialDegreeIdeal.maximalIdealGenerators_mem_maximalIdeal C hS (Sum.inl i)
  refine ⟨MonomialDegreeIdeal.boundaryEquation_mem C hS i, fun hu => ?_⟩
  have h2 := (NormalAffineChart.isUnitIn_iff_isUnit (MonomialDegreeIdeal.maximalIdealGenerators C (MonomialDegreeIdeal.boundaryEquation_mem C hS) (Sum.inl i))).1 hu
  exact (IsLocalRing.mem_maximalIdeal _).1 h h2

theorem mem_spec_of_isValuationSubalgebra {X : PointSpace k K} (hX : IsNormalVariety X) {chart O : Subalgebra k K} (hsub : spec chart ⊆ X)
    (hO : O ∈ X) (hval : IsValuationSubalgebra O) (hle : chart ≤ O) : O ∈ spec chart := by
  have hB := chartAxioms_of_isNoetherianRing k
  obtain ⟨R1, ⟨hR1, hdom⟩, -⟩ := hB.centre (hB.val hval).1 hle
  have e := hX.2 R1 (hsub hR1) O hO O hval hdom ⟨le_rfl, subset_rfl⟩
  rw [← e]; exact hR1

theorem exists_isUnitIn_mul_mem_of_mem_spec {chart O : Subalgebra k K} (hOA : O ∈ spec chart) (hAR : chart ≤ R) :
    ∀ t ∈ O, ∃ s ∈ R, IsUnitIn O s ∧ s * t ∈ R := by
  have hB := chartAxioms_of_isNoetherianRing k
  obtain ⟨-, -, hfr⟩ := hB.spec_iff.1 hOA
  intro t ht
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hfr t ht
  refine ⟨b, hAR hb, hu, ?_⟩
  rw [show b * (a / b) = a by field_simp [hu.2.1]]; exact hAR ha

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K}

theorem mem_spanIn_singleton_of_mem_nonUnitsIn {O : Subalgebra k K} (hRO : R ≤ O) (hval : IsValuationSubalgebra O) [IsNoetherianRing O]
    (hcen : ∀ t ∈ O, ∃ s ∈ R, IsUnitIn O s ∧ s * t ∈ R) {x : K} (hxO : x ∈ nonUnitsIn O) (hx0 : x ≠ 0)
    (hpr : IsPrimeElementIn R x) (hxnu : x ∈ nonUnitsIn R) {z : K} (hz : z ∈ R) (hzO : z ∈ nonUnitsIn O) : z ∈ spanIn R {x} := by
  by_cases hz0 : z = 0
  · subst hz0; exact mem_spanIn_singleton_iff.2 ⟨0, R.zero_mem, by ring⟩
  set z' : O := ⟨z, hRO hz⟩ with hz'
  set x' : O := ⟨x, hRO hxnu.1⟩ with hx'
  have hI : Ideal.span {z'} ≠ ⊤ := by
    intro htop
    rw [Ideal.span_singleton_eq_top] at htop
    exact hzO.2 ((NormalAffineChart.isUnitIn_iff_isUnit z').2 htop)
  have hK := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {z'}) hI
  have hx'0 : x' ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨n, hn⟩ : ∃ n, x' ∉ Ideal.span {z'} ^ n := by
    by_contra hc; push Not at hc
    apply hx'0
    have : x' ∈ ⨅ i, Ideal.span {z'} ^ i := (Submodule.mem_iInf _).2 hc
    rw [hK] at this; exact this
  rw [Ideal.span_singleton_pow] at hn
  have hq : x / z ^ n ∉ O := by
    intro hq
    apply hn
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨x / z ^ n, hq⟩, Subtype.ext ?_⟩
    show x / z ^ n * z ^ n = x
    field_simp
  have hinv : z ^ n / x ∈ O := by
    rcases hval (x / z ^ n) with h | h
    · exact absurd h hq
    · rwa [inv_div] at h
  obtain ⟨s, hsR, hsU, hsm⟩ := hcen _ hinv
  have e : s * z ^ n = (s * (z ^ n / x)) * x := by field_simp
  have hmem : s * z ^ n ∈ spanIn R {x} := by rw [e]; exact mem_spanIn_singleton_iff.2 ⟨_, hsm, rfl⟩
  rcases hpr _ _ hsR (R.pow_mem hz n) hmem with h | h
  · exfalso
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 h
    exact (mul_mem_nonUnitsIn (hRO hr) hxO).2 hsU
  · exact mem_spanIn_singleton_of_pow_mem hpr hxnu hz n h

theorem le_of_forall_mem_nonUnitsIn {O O' : Subalgebra k K} (hRO' : R ≤ O') (hcen : ∀ t ∈ O, ∃ s ∈ R, IsUnitIn O s ∧ s * t ∈ R)
    (hP : ∀ z ∈ R, z ∈ nonUnitsIn O' → z ∈ nonUnitsIn O) : O ≤ O' := by
  intro t ht
  obtain ⟨s, hsR, hsU, hst⟩ := hcen t ht
  have hsU' : IsUnitIn O' s := by
    by_contra hn
    exact (hP s hsR ⟨hRO' hsR, hn⟩).2 hsU
  have e : t = (s * t) * s⁻¹ := by field_simp [hsU.2.1]
  rw [e]; exact O'.mul_mem (hRO' hst) hsU'.2.2

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop
