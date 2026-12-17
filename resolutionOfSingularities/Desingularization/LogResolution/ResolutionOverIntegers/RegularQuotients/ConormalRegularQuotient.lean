import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.ConormalFreeLocalization
open scoped BigOperators
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras
universe u

namespace RegularQuotientLocalFreeness

theorem exists_notMem_mul_mem_of_algebraMap_mem_map {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] (I : Ideal R) (w : R)
    (hw : algebraMap R (Localization.AtPrime P) w ∈ I.map (algebraMap R (Localization.AtPrime P))) :
    ∃ v ∉ P, v * w ∈ I := by
  obtain ⟨⟨x1, x2⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl _).mp hw
  rw [← map_mul] at hx
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl _).mp hx
  refine ⟨c * x2, P.primeCompl.mul_mem c.2 x2.2, ?_⟩
  have : (c : R) * x2 * w = c * (w * x2) := by ring
  rw [this, hc]; exact I.mul_mem_left _ x1.2

theorem isRegularLocalRing_localization_quotient_map {R : Type*} [CommRing R] (I : Ideal R) (Q : Ideal (R ⧸ I)) [Q.IsPrime]
    [IsRegularRing (R ⧸ I)] :
    IsRegularLocalRing (Localization.AtPrime (Q.comap (Ideal.Quotient.mk I)) ⧸
      I.map (algebraMap R (Localization.AtPrime (Q.comap (Ideal.Quotient.mk I))))) := by
  set P := Q.comap (Ideal.Quotient.mk I)
  have hM : Algebra.algebraMapSubmonoid (R ⧸ I) P.primeCompl = Q.primeCompl := by
    ext x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [Algebra.algebraMapSubmonoid, Submonoid.mem_map]
    constructor
    · rintro ⟨r', hr', hrr⟩
      rw [← hrr]; exact hr'
    · intro hx; exact ⟨r, hx, rfl⟩
  have : IsLocalization Q.primeCompl
      (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P))) :=
    hM ▸ (inferInstance : IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ I) P.primeCompl) _)
  let e := IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q)
    (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P)))
  exact IsRegularLocalRing.of_ringEquiv e.toRingEquiv

theorem exists_local_generators_and_relations_mem (h : KerOfRegularQuotientGeneratedByParameters.{u}) {R : Type u} [CommRing R] [IsRegularRing R] (I : Ideal R) (P : Ideal R)
    [P.IsPrime] [IsRegularLocalRing (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P)))] :
    ∃ (s : ℕ) (y : Fin s → R) (_ : ∀ i, y i ∈ I),
      (∀ z ∈ I, ∃ t ∉ P, ∃ e : Fin s → R, t * z = ∑ i, e i * y i) ∧
      (∀ a : Fin s → R, ∑ i, a i * y i ∈ I ^ 2 → ∀ i, ∃ v ∉ P, v * a i ∈ I) := by
  classical
  obtain ⟨s, x, ⟨hxm, hxli⟩, hIp, -⟩ := h (Localization.AtPrime P) (I.map (algebraMap R (Localization.AtPrime P)))
  have hlift : ∀ i, ∃ y : R, y ∈ I ∧ ∃ t : P.primeCompl,
      x i = algebraMap R (Localization.AtPrime P) y * IsLocalization.mk' (Localization.AtPrime P) (1 : R) t := by
    intro i
    have : x i ∈ I.map (algebraMap R (Localization.AtPrime P)) := hIp ▸ Ideal.subset_span ⟨i, rfl⟩
    obtain ⟨⟨y, t⟩, hyt⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl _).mp this
    refine ⟨y, y.2, t, ?_⟩
    rw [← IsLocalization.mk'_eq_mul_mk'_one, IsLocalization.eq_mk'_iff_mul_eq]
    exact hyt
  choose y hyI t ht using hlift
  refine ⟨s, y, hyI, ?_, ?_⟩
  · intro z hz
    have hz' : algebraMap R (Localization.AtPrime P) z ∈ Ideal.span (Set.range x) :=
      hIp ▸ Ideal.mem_map_of_mem _ hz
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hz'
    let g : Fin s → Localization.AtPrime P := fun i => c i * IsLocalization.mk' (Localization.AtPrime P) (1 : R) (t i)
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples P.primeCompl Finset.univ g
    choose e he using fun j => hb j (Finset.mem_univ j)
    have hmap : algebraMap R (Localization.AtPrime P) ((b : R) * z) =
        algebraMap R (Localization.AtPrime P) (∑ i, e i * y i) := by
      rw [map_mul, ← hc, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, he i, ht i, smul_eq_mul, Algebra.smul_def]
      simp only [g]; ring
    obtain ⟨c', hc'⟩ := (IsLocalization.eq_iff_exists P.primeCompl _).mp hmap
    refine ⟨c' * b, P.primeCompl.mul_mem c'.2 b.2, fun i => c' * e i, ?_⟩
    rw [mul_assoc, hc', Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro a ha i
    have ha' : algebraMap R (Localization.AtPrime P) (∑ j, a j * y j) ∈ Ideal.span (Set.range x) ^ 2 := by
      rw [← hIp, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ ha
    have hsum : algebraMap R (Localization.AtPrime P) (∑ j, a j * y j) =
        ∑ j, (algebraMap R (Localization.AtPrime P) (a j * t j)) * x j := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hs := IsLocalization.mk'_spec (Localization.AtPrime P) (1 : R) (t j)
      rw [map_one] at hs
      rw [ht j, map_mul, map_mul]
      linear_combination (-(algebraMap R (Localization.AtPrime P) (a j) * algebraMap R _ (y j))) * hs
    rw [hsum] at ha'
    have hq := mem_span_of_sum_mul_mem_span_sq x hxm hxli _ ha' i
    rw [← hIp] at hq
    obtain ⟨v, hv, hva⟩ := exists_notMem_mul_mem_of_algebraMap_mem_map P I _ hq
    refine ⟨v * t i, P.primeCompl.mul_mem hv (t i).2, ?_⟩
    have : v * ↑(t i) * a i = v * (a i * t i) := by ring
    rw [this]; exact hva

end RegularQuotientLocalFreeness

open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.RegularQuotientLocalFreeness in
theorem conormalOfRegularQuotientProjective (h : KerOfRegularQuotientGeneratedByParameters.{u}) : ConormalOfRegularQuotientProjective.{u} := by
  intro R _ I hR hA
  have := hR
  have := hA
  have : Module.Finite R I.Cotangent := Module.Finite.of_surjective I.toCotangent I.toCotangent_surjective
  have : Module.Finite (R ⧸ I) I.Cotangent := Module.Finite.of_restrictScalars_finite R _ _
  have : Module.FinitePresentation (R ⧸ I) I.Cotangent := Module.finitePresentation_of_finite _ _
  refine Module.projective_of_localization_maximal fun Q hQ => ?_
  have := isRegularLocalRing_localization_quotient_map I Q
  obtain ⟨s, y, hyI, hgen, hind⟩ := exists_local_generators_and_relations_mem h I (Q.comap (Ideal.Quotient.mk I))
  have hfree := free_localizedModule_of_local_generators_relations Q (fun i => I.toCotangent ⟨y i, hyI i⟩) ?_ ?_
  · infer_instance
  · intro x
    obtain ⟨⟨z, hz⟩, rfl⟩ := I.toCotangent_surjective x
    obtain ⟨t, ht, e, he⟩ := hgen z hz
    refine ⟨Ideal.Quotient.mk I t, ht, fun i => Ideal.Quotient.mk I (e i), ?_⟩
    simp only [← Ideal.Quotient.algebraMap_eq, algebraMap_smul, ← map_smul, ← map_sum]
    congr 1
    apply Subtype.ext
    simp [he]
  · intro α hα i
    choose a ha using fun j => Ideal.Quotient.mk_surjective (α j)
    have hα' : (∑ j, a j * y j) ∈ I ^ 2 := by
      have h0 : I.toCotangent (∑ j, a j • (⟨y j, hyI j⟩ : I)) = 0 := by
        rw [← hα, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, ← ha j, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
      rw [Ideal.toCotangent_eq_zero] at h0
      simpa [Submodule.coe_sum] using h0
    obtain ⟨v, hv, hva⟩ := hind a hα' i
    refine ⟨Ideal.Quotient.mk I v, hv, ?_⟩
    rw [← ha i, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hva

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras
