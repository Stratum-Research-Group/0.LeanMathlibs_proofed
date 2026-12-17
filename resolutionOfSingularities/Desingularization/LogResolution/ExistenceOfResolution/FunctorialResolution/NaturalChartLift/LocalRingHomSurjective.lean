import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.RegularChartLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.LocalRingHomSurjective
open AlgebraicGeometry CategoryTheory

universe u

section

set_option backward.isDefEq.respectTransparency.types false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.localRingHom_surjective_of_openImmersion {A B : Type u} [CommRing A] [CommRing B] (f : B →+* A)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom f))] (P : PrimeSpectrum A) :
    Function.Surjective (Localization.localRingHom (PrimeSpectrum.comap (CommRingCat.ofHom f).hom P).asIdeal
      P.asIdeal (CommRingCat.ofHom f).hom rfl) := by
  have heq := Scheme.localRingHom_comp_stalkIso (CommRingCat.ofHom f) P
  haveI hiso : IsIso ((Spec.map (CommRingCat.ofHom f)).stalkMap (P : Spec (CommRingCat.of A))) :=
    inferInstance
  have hL : CommRingCat.ofHom (Localization.localRingHom
      (PrimeSpectrum.comap (CommRingCat.ofHom f).hom P).asIdeal
      P.asIdeal (CommRingCat.ofHom f).hom rfl) =
      (Spec.stalkIso (CommRingCat.of B) (PrimeSpectrum.comap (CommRingCat.ofHom f).hom P)).inv ≫
      (Spec.map (CommRingCat.ofHom f)).stalkMap P ≫ (Spec.stalkIso (CommRingCat.of A) P).hom := by
    rw [← heq]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  haveI : IsIso (CommRingCat.ofHom (Localization.localRingHom
      (PrimeSpectrum.comap (CommRingCat.ofHom f).hom P).asIdeal
      P.asIdeal (CommRingCat.ofHom f).hom rfl)) := by
    rw [hL]
    refine @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
      (@IsIso.comp_isIso _ _ _ _ _ _ _ hiso inferInstance)
  exact (ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom (Localization.localRingHom
    (PrimeSpectrum.comap (CommRingCat.ofHom f).hom P).asIdeal P.asIdeal
      (CommRingCat.ofHom f).hom rfl))).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.injective_and_fraction_of_openImmersion {A B : Type u} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    (f : B →+* A) [IsOpenImmersion (Spec.map (CommRingCat.ofHom f))] :
    Function.Injective f ∧ ∀ x : A, ∃ a c : B, c ≠ 0 ∧ f c * x = f a := by
  have hopen : IsOpen (Set.range (PrimeSpectrum.comap f)) :=
    (Spec.map (CommRingCat.ofHom f)).isOpenEmbedding.isOpen_range
  let botA : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
  let botB : PrimeSpectrum B := ⟨⊥, Ideal.isPrime_bot⟩
  have hbot : botB ∈ Set.range (PrimeSpectrum.comap f) := by
    have hsp : botB ⤳ PrimeSpectrum.comap f botA :=
      (PrimeSpectrum.le_iff_specializes _ _).1 (fun x hx => by simp [botB] at hx; simp [hx])
    exact hsp.mem_open hopen ⟨botA, rfl⟩
  obtain ⟨P, hP⟩ := hbot
  have hPa : (PrimeSpectrum.comap f P).asIdeal = ⊥ := by rw [hP]
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    have : b ∈ (PrimeSpectrum.comap f P).asIdeal := by
      rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, hb]; exact Ideal.zero_mem _
    rwa [hPa, Ideal.mem_bot] at this
  refine ⟨hinj, fun x => ?_⟩
  obtain ⟨y, hy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.localRingHom_surjective_of_openImmersion f P (algebraMap A (Localization.AtPrime P.asIdeal) x)
  obtain ⟨⟨b, ⟨c, hc⟩⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (M := (Ideal.comap f P.asIdeal).primeCompl)
      (S := Localization.AtPrime (Ideal.comap f P.asIdeal)) y
  have hy' : Localization.localRingHom (Ideal.comap f P.asIdeal) P.asIdeal f rfl
      (IsLocalization.mk' _ b (⟨c, hc⟩ : (Ideal.comap f P.asIdeal).primeCompl)) =
      algebraMap A (Localization.AtPrime P.asIdeal) x := hy
  rw [Localization.localRingHom_mk'] at hy'
  have hc0 : c ≠ 0 := by
    intro h; apply hc; rw [h]; exact Ideal.zero_mem _
  refine ⟨b, c, hc0, ?_⟩
  have h1 := (IsLocalization.mk'_eq_iff_eq_mul).1 hy'
  have h2 : algebraMap A (Localization.AtPrime P.asIdeal) (f c * x) = algebraMap A _ (f b) := by
    rw [map_mul, mul_comm]; exact h1.symm
  exact IsLocalization.injective (Localization.AtPrime P.asIdeal)
    (Ideal.primeCompl_le_nonZeroDivisors P.asIdeal) h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.LocalRingHomSurjective
