import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.ElementOneInOpen
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.AwayLiftOfOpenImmersion
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.exists_away_lift_of_openImmersion {R RB Q : Type u} [CommRing R] [CommRing RB] [CommRing Q] (f : RB →+* R) (ψ : RB →+* Q)
    (e : Q →+* R) (he : Function.Surjective e) (hef : e.comp ψ = f)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom f))] {ι : Type} (s : Finset ι) (a : ι → Q)
    (ha : ∀ i ∈ s, IsUnit (e (a i))) :
    ∃ (c : Q) (_ : e c = 1) (tR : R →+* Localization.Away c),
      tR.comp f = (algebraMap Q _).comp ψ ∧
      (∀ eA : Localization.Away c →+* R, eA.comp (algebraMap Q _) = e → ∀ x, eA (tR x) = x) ∧
      ∀ i ∈ s, IsUnit (algebraMap Q (Localization.Away c) (a i)) := by
  classical
  let W : Set (PrimeSpectrum Q) :=
    {P | PrimeSpectrum.comap ψ P ∈ Set.range (PrimeSpectrum.comap f)} ∩
      ⋂ i ∈ s, (PrimeSpectrum.basicOpen (a i) : Set (PrimeSpectrum Q))
  have hopen : IsOpen (Set.range (PrimeSpectrum.comap f)) :=
    (Spec.map (CommRingCat.ofHom f)).isOpenEmbedding.isOpen_range
  have hWopen : IsOpen W :=
    (hopen.preimage (PrimeSpectrum.continuous_comap ψ)).inter
      (isOpen_biInter_finset fun i _ => (PrimeSpectrum.basicOpen (a i)).isOpen)
  have hV : ∀ P : PrimeSpectrum Q, RingHom.ker e ≤ P.asIdeal → P ∈ W := by
    intro P hker
    let u : PrimeSpectrum R := ⟨P.asIdeal.map e, Ideal.map_isPrime_of_surjective he hker⟩
    have hPu : (P.asIdeal.map e).comap e = P.asIdeal := by
      rw [Ideal.comap_map_of_surjective _ he, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker]
    refine ⟨⟨u, PrimeSpectrum.ext ?_⟩, ?_⟩
    · rw [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal, ← hPu, Ideal.comap_comap, hef]
    · simp only [Set.mem_iInter]
      intro i hi hai
      have h1 : e (a i) ∈ u.asIdeal := Ideal.mem_map_of_mem _ hai
      exact u.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 (ha i hi))
  obtain ⟨c₀, hc₀, hD⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.exists_element_one_in_open e W hWopen hV
  have hb : ∀ i ∈ s, ∃ b, e (a i * b) = 1 := by
    intro i hi
    obtain ⟨w, hw⟩ := ha i hi
    obtain ⟨b, hb⟩ := he (↑w⁻¹ : R)
    exact ⟨b, by rw [map_mul, hb, ← hw, Units.mul_inv]⟩
  choose! b hbm using hb
  let c := c₀ * ∏ i ∈ s, (a i * b i)
  have hc : e c = 1 := by
    simp only [c, map_mul, map_prod]
    rw [hc₀, one_mul]
    exact Finset.prod_eq_one (fun i hi => by rw [← map_mul]; exact hbm i hi)
  have hDc : ∀ P : PrimeSpectrum Q, c ∉ P.asIdeal → P ∈ W := fun P hP =>
    hD P (fun h => hP (P.asIdeal.mul_mem_right _ h))
  have hunit_c : ∀ i ∈ s, IsUnit (algebraMap Q (Localization.Away c) (a i)) := by
    intro i hi
    have hdvd : a i ∣ c :=
      Dvd.dvd.mul_left (dvd_trans (dvd_mul_right _ _) (Finset.dvd_prod_of_mem _ hi)) _
    exact isUnit_of_dvd_unit (map_dvd _ hdvd) (IsLocalization.Away.algebraMap_isUnit c)
  let φ := Spec.map (CommRingCat.ofHom (algebraMap Q (Localization.Away c))) ≫
    Spec.map (CommRingCat.ofHom ψ)
  have hr : Set.range φ ⊆ Set.range (Spec.map (CommRingCat.ofHom f)) := by
    rintro _ ⟨y, rfl⟩
    let y' : PrimeSpectrum (Localization.Away c) := y
    have hy : c ∉ (PrimeSpectrum.comap (algebraMap Q (Localization.Away c)) y').asIdeal := by
      intro h
      change algebraMap Q (Localization.Away c) c ∈ y'.asIdeal at h
      exact y'.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.Away.algebraMap_isUnit c))
    obtain ⟨⟨x, hx⟩, -⟩ := hDc _ hy
    exact ⟨x, hx⟩
  have hl : IsOpenImmersion.lift (Spec.map (CommRingCat.ofHom f)) φ hr ≫
      Spec.map (CommRingCat.ofHom f) = φ :=
    IsOpenImmersion.lift_fac _ _ _
  refine ⟨c, hc, (Spec.preimage (IsOpenImmersion.lift (Spec.map (CommRingCat.ofHom f)) φ hr)).hom,
    ?_, ?_, hunit_c⟩
  · have h1 : Spec.map (CommRingCat.ofHom f ≫
        Spec.preimage (IsOpenImmersion.lift (Spec.map (CommRingCat.ofHom f)) φ hr)) =
        Spec.map (CommRingCat.ofHom ψ ≫ CommRingCat.ofHom (algebraMap Q (Localization.Away c))) := by
      rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, hl]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  · intro eA heA x
    have h1 : Spec.map (CommRingCat.ofHom eA) ≫
        IsOpenImmersion.lift (Spec.map (CommRingCat.ofHom f)) φ hr = 𝟙 _ := by
      rw [← cancel_mono (Spec.map (CommRingCat.ofHom f)), Category.assoc, hl, Category.id_comp]
      simp only [φ]
      rw [← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      rw [← hef, ← heA]
      rfl
    have h2 : Spec.preimage (IsOpenImmersion.lift (Spec.map (CommRingCat.ofHom f)) φ hr) ≫
        CommRingCat.ofHom eA = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, h1, Spec.map_id]
    exact congrArg (fun φ => φ.hom x) h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.AwayLiftOfOpenImmersion
