import Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.LocalEmbeddings
namespace Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.LocalCharacters
universe u

section

section

variable {A K : Type u} [CommRing A] [Field K] [Algebra A K]
variable {C C' : Type u} [CommRing C] [IsDomain C] [Algebra A C] [CommRing C'] [IsDomain C'] [Algebra A C']
variable (j : C →ₐ[A] K) (hj : Function.Injective j) (j' : C' →ₐ[A] K) (hj' : Function.Injective j')
variable (𝔓 : Ideal C) [𝔓.IsPrime] (𝔮 : Ideal C') [𝔮.IsPrime]

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.exists_localization_comparison (φ : C' →ₐ[A] Localization.AtPrime 𝔓) (hφ : ∀ c, _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding j hj 𝔓 (φ c) = j' c)
    (h𝔮 : ∀ c, c ∈ 𝔮 ↔ ¬ IsUnit (φ c)) :
    ∃ χ : Localization.AtPrime 𝔮 →ₐ[A] Localization.AtPrime 𝔓,
      (∀ z, _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding j hj 𝔓 (χ z) = _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding j' hj' 𝔮 z) ∧ ∀ w, IsUnit (χ w) → IsUnit w := by
  have hunits : ∀ y : 𝔮.primeCompl, IsUnit (φ y) := fun y => by
    by_contra hnu
    exact (Ideal.mem_primeCompl_iff.mp y.2) ((h𝔮 _).mpr hnu)
  obtain ⟨χ, hχmk⟩ : ∃ χ : Localization.AtPrime 𝔮 →ₐ[A] Localization.AtPrime 𝔓,
      ∀ c (s : 𝔮.primeCompl), χ (IsLocalization.mk' _ c s) * φ s = φ c :=
    ⟨IsLocalization.liftAlgHom hunits, fun c s =>
      (mul_comm _ _).trans ((IsLocalization.lift_mk'_spec hunits c _ s).mp rfl).symm⟩
  refine ⟨χ, fun z => ?_, fun w hw => ?_⟩
  · obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.mk'_surjective 𝔮.primeCompl z
    have hcs' : IsLocalization.mk' (Localization.AtPrime 𝔮) c s = z := hcs
    subst hcs'
    have h1 := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_mk'_mul j' hj' 𝔮 c s
    have h2 : _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding j hj 𝔓 (χ (IsLocalization.mk' _ c s)) * j' s = j' c := by
      rw [← hφ, ← hφ, ← map_mul, hχmk]
    exact mul_right_cancel₀ (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.isUnit_of_primeCompl j' hj' 𝔮 s).ne_zero (h2.trans h1.symm)
  · obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.mk'_surjective 𝔮.primeCompl w
    have hcs' : IsLocalization.mk' (Localization.AtPrime 𝔮) c s = w := hcs
    subst hcs'
    rw [IsLocalization.AtPrime.isUnit_mk'_iff _ 𝔮 c s]
    refine Ideal.mem_primeCompl_iff.mpr fun hc => (h𝔮 c).mp hc ?_
    rw [← hχmk c s]
    exact hw.mul (hunits s)

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localization_comparison_surjective (χ : Localization.AtPrime 𝔮 →ₐ[A] Localization.AtPrime 𝔓)
    (hχ : ∀ z, _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding j hj 𝔓 (χ z) = _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding j' hj' 𝔮 z) (hχloc : ∀ w, IsUnit (χ w) → IsUnit w)
    (hCle : j.range ≤ (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding j' hj' 𝔮).range) : Function.Surjective χ := by
  have hpre : ∀ c : C, ∃ c', χ c' = algebraMap C (Localization.AtPrime 𝔓) c := by
    intro c
    obtain ⟨c', hc'⟩ := (AlgHom.mem_range _).mp (hCle (AlgHom.mem_range_self _ c))
    exact ⟨c', _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_injective j hj 𝔓 (by rw [hχ, hc', _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_algebraMap])⟩
  intro z
  obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.mk'_surjective 𝔓.primeCompl z
  have hcs' : IsLocalization.mk' (Localization.AtPrime 𝔓) c s = z := hcs
  subst hcs'
  obtain ⟨c', hc'⟩ := hpre c
  obtain ⟨s', hs'⟩ := hpre s
  have hsR := IsLocalization.map_units (Localization.AtPrime 𝔓) s
  have hsu : IsUnit s' := hχloc s' (hs' ▸ hsR)
  refine ⟨c' * ↑hsu.unit⁻¹, mul_right_cancel₀ hsR.ne_zero ?_⟩
  rw [IsLocalization.mk'_spec, map_mul, ← hs', mul_assoc, ← map_mul, IsUnit.val_inv_mul, map_one,
    mul_one, hc']

end

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.map_eq_span_of_local_hom {A S R : Type u} [CommRing A] [CommRing S] [CommRing R] [IsDomain R] [Algebra A S]
    [Algebra A R] (χ : S →ₐ[A] R) (hloc : ∀ w, IsUnit (χ w) → IsUnit w) {J : Ideal A} {f : A} (hf : f ∈ J)
    {x : S} (hS : J.map (algebraMap A S) = Ideal.span {x})
    (hR : J.map (algebraMap A R) = Ideal.span {algebraMap A R f}) (hfR : algebraMap A R f ≠ 0) :
    J.map (algebraMap A S) = Ideal.span {algebraMap A S f} := by
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (hS ▸ Ideal.mem_map_of_mem (algebraMap A S) hf)
  have hmap : (J.map (algebraMap A S)).map (χ : S →+* R) = J.map (algebraMap A R) := by
    rw [Ideal.map_map, χ.comp_algebraMap]
  have hmem : χ x ∈ Ideal.span {algebraMap A R f} := by
    rw [← hR, ← hmap, hS]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hmem
  have hfw : χ w * v * algebraMap A R f = 1 * algebraMap A R f := by
    rw [mul_assoc, hv, ← map_mul, hw, χ.commutes, one_mul]
  have hwu : IsUnit w := hloc w (IsUnit.of_mul_eq_one _ (mul_right_cancel₀ hfR hfw))
  rw [hS, ← hw, mul_comm w, Ideal.span_singleton_mul_right_unit hwu]

end

end Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.LocalCharacters
