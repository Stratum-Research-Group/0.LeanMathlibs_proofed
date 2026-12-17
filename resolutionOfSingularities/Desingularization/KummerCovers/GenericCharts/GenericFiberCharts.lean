import Desingularization.KummerCovers.GenericCharts.RankOneCone
import Desingularization.SmoothGenericFiberBaseChange
import Desingularization.SmoothGenericFiberOfIso
import Desingularization.BlowupIsoAwayFromCenter

open AlgebraicGeometry CategoryTheory Limits Desingularization.ResidueCharZero

universe u
namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

theorem isLocalizationAway_fractionRing {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {ϖ : A} (hϖ : Irreducible ϖ) : IsLocalization.Away ϖ (FractionRing A) where
  map_units := by
    rintro ⟨_, n, rfl⟩
    refine IsUnit.mk0 _ ?_
    rw [map_pow]
    exact pow_ne_zero _ fun h0 => hϖ.ne_zero ((IsFractionRing.to_map_eq_zero_iff (K := FractionRing A)).mp h0)
  surj z := by
    obtain ⟨⟨a, b, hb⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors A) z
    obtain ⟨n, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hb) hϖ
    refine ⟨⟨a * ↑w⁻¹, ⟨ϖ ^ n, n, rfl⟩⟩, ?_⟩
    simp only at hz ⊢
    rw [hw, map_mul] at hz
    rw [map_mul, ← hz, mul_assoc, mul_comm (algebraMap A (FractionRing A) ↑w), mul_assoc, ← map_mul]
    simp
  exists_of_eq {x y} hxy := ⟨1, by rw [IsFractionRing.injective A (FractionRing A) hxy]⟩

theorem range_specMap_away {O' : Type u} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] {ϖ' : O'}
    (hϖ' : Irreducible ϖ') (S : Type u) [CommRing S] [Algebra O' S] [IsLocalization.Away ϖ' S] :
    Set.range (Spec.map (CommRingCat.ofHom (algebraMap O' S))) = {x | x ≠ IsLocalRing.closedPoint O'} := by
  have h := PrimeSpectrum.localization_away_comap_range S ϖ'
  have hmax : IsLocalRing.maximalIdeal O' = Ideal.span {ϖ'} := hϖ'.maximalIdeal_eq
  have key : ∀ x : PrimeSpectrum O', ϖ' ∈ x.asIdeal ↔ x = IsLocalRing.closedPoint O' := by
    intro x
    constructor
    · intro hx
      refine PrimeSpectrum.ext ?_
      have hle : IsLocalRing.maximalIdeal O' ≤ x.asIdeal := by
        rw [hmax, Ideal.span_le, Set.singleton_subset_iff]
        exact hx
      exact ((IsLocalRing.maximalIdeal.isMaximal O').eq_of_le x.isPrime.ne_top hle).symm
    · rintro rfl
      exact (IsLocalRing.mem_maximalIdeal _).2 hϖ'.not_isUnit
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    have hy : PrimeSpectrum.comap (algebraMap O' S) y ∈ Set.range (PrimeSpectrum.comap (algebraMap O' S)) :=
      ⟨y, rfl⟩
    rw [h] at hy
    exact fun hc => (PrimeSpectrum.mem_basicOpen _ _).1 hy ((key _).2 hc)
  · intro hx
    have hx' : x ∈ Set.range (PrimeSpectrum.comap (algebraMap O' S)) := by
      rw [h]
      exact (PrimeSpectrum.mem_basicOpen _ _).2 (mt (key x).1 hx)
    obtain ⟨y, hy⟩ := hx'
    exact ⟨y, hy⟩

theorem genericCharts_exist : ToricChartsAwayFromClosedPoint.{u} := by
  intro O _ _ _ h0 X f hf B hB J W π hπ m O' _ _ _ _ ϖ ϖ' hm hϖ hϖ' he hfin
  set p := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.BaseChangeToSpec f π O' with hp
  set G := specialFiberCompl p with hG
  have hrange : ∀ (S : Type u) [CommRing S] [Algebra O' S] [IsLocalization.Away ϖ' S],
      Set.range (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap O' S)))) = (G : Set _) := by
    intro S _ _ _
    rw [Scheme.Pullback.range_fst, range_specMap_away hϖ' S]
    rfl
  have hj : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap O' (Localization.Away ϖ')))) :=
    IsOpenImmersion.of_isLocalization ϖ'
  set e := awayPullbackFst p ϖ' with he'

  have hiso : IsIso (fromAwayNormalization f π O' ϖ' ∣_ G) := by
    have hsnd : IsIso (pullback.snd e G.ι) := by
      have hr : Set.range (pullback.snd e G.ι) = Set.range (𝟙 (G : Scheme.{u})) := by
        ext x
        rw [Scheme.Pullback.range_snd, Set.mem_preimage, he', awayPullbackFst, hrange (Localization.Away ϖ')]
        exact ⟨fun _ => ⟨x, rfl⟩, fun _ => x.2⟩
      have h := IsOpenImmersion.isoOfRangeEq_hom_fac (pullback.snd e G.ι) (𝟙 _) hr
      rw [Category.comp_id] at h
      rw [← h]
      infer_instance
    have h2 : IsIso (pullback.snd e G.ι).fromNormalization := by
      have : IsIntegralHom (pullback.snd e G.ι) := inferInstance
      rw [← (pullback.snd e G.ι).toNormalization_fromNormalization] at hsnd
      exact IsIso.of_isIso_comp_left (pullback.snd e G.ι).toNormalization _
    have h3 : IsIso (pullback.snd e.fromNormalization G.ι) := by
      rw [← e.normalizationPullback_snd G.ι] at h2
      exact IsIso.of_isIso_comp_left (e.normalizationPullback G.ι) _
    rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict] at h3
    exact IsIso.of_isIso_comp_left (pullbackRestrictIsoRestrict e.fromNormalization G).hom _
  refine ⟨hiso, fun v hv => ?_⟩

  have hinj : Function.Injective (algebraMap O O') :=
    injective_algebraMap_of_irreducible O O' ϖ hϖ (by rw [he]; exact pow_ne_zero _ hϖ'.ne_zero)
  have hW : HasSmoothGenericFibre (π ≫ f) := by
    refine smoothGenericFibreOfIso O X W f π (blowupIsoAwayFromCentre X W π J hπ.2.1 (genericFibre f) ?_) hf.2.2.2.2
    intro x hx hxU
    have hxB : x ∈ specialFiber f := hB ▸ hπ.1 hx
    exact hxU hxB
  have hgen : HasSmoothGenericFibre p := smoothGenericFibreBaseChange O O' hinj W (π ≫ f) hW
  have hsm : Smooth (G.ι ≫ p) := by
    have : IsLocalization.Away ϖ' (FractionRing O') := isLocalizationAway_fractionRing hϖ'
    have hj' : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap O' (FractionRing O')))) :=
      IsOpenImmersion.of_isLocalization ϖ'
    have hfac := IsOpenImmersion.isoOfRangeEq_hom_fac
      (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap O' (FractionRing O'))))) G.ι
      (by rw [hrange (FractionRing O'), Scheme.Opens.range_ι])
    have hsnd : Smooth (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap O' (FractionRing O'))))) := hgen
    rw [← Iso.eq_inv_comp] at hfac
    rw [hfac, Category.assoc, pullback.condition]
    infer_instance
  refine toricChartAt_of_smooth O' hϖ' _ (fromAwayNormalization f π O' ϖ' ⁻¹ᵁ G) ?_ v hv
  rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
  infer_instance

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
