import Desingularization.FunctorialResolution.BlowupChartLocalizationMaps.LocalizationMaps
import Desingularization.FunctorialResolution.ChainConstruction.ValuationBounds
import Desingularization.FunctorialResolution.NormalizedChartIdeals.Idempotents
import Desingularization.FunctorialResolution.NormalizedChartCompatibility.WeightedFittingIdeals
import Desingularization.FunctorialResolution.NormalizedBlowupOverlaps.ChartsAgree
import Desingularization.FunctorialResolution.FormalTubes.FittingPrimes.JacobianDeterminants
import Desingularization.FunctorialResolution.FormalTubes.FittingChartEqualsBlowupChart
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PointsOfCharts
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

universe u

namespace Desingularization.FunctorialResolution.TubeChartRoofs

open Desingularization.FunctorialResolution.BlowupChartLocalizationMaps

section

theorem blowupChart_map_algebraMap {R₀ R₀' : Type u} [CommRing R₀] [CommRing R₀'] [Algebra R₀ R₀'] {I : Ideal R₀} {f : R₀}
    (α : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I f →+* Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra (I.map (algebraMap R₀ R₀')) (algebraMap R₀ R₀' f))
    (hc : ∀ x, ((α x : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra (I.map (algebraMap R₀ R₀')) (algebraMap R₀ R₀' f)) :
      Localization.Away (algebraMap R₀ R₀' f)) = localizationMap (R₀' := R₀') f (x : Localization.Away f)) (r : R₀) :
    α (algebraMap R₀ _ r) = algebraMap R₀' _ (algebraMap R₀ R₀' r) := by
  apply Subtype.ext
  exact (hc _).trans (localizationMap_algebraMap f r)

theorem overlap_equiv_algebraMap {R₀ : Type u} [CommRing R₀] {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂] [Algebra R₀ A₁]
    [Algebra R₀ A₂] (x : A₁) (x' : A₂) (Φ : Localization.Away x ≃ₐ[R₀] Localization.Away x') (r : R₀) :
    ((Φ : Localization.Away x →+* Localization.Away x').comp (algebraMap A₁ (Localization.Away x)))
      (algebraMap R₀ A₁ r) = algebraMap A₂ (Localization.Away x') (algebraMap R₀ A₂ r) := by
  show Φ (algebraMap A₁ _ (algebraMap R₀ A₁ r)) = _
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  exact Φ.commutes r

theorem equivOfEq_algebraMap {R₀ L : Type u} [CommRing R₀] [CommRing L] [Algebra R₀ L] {A₁ A₂ : Subalgebra R₀ L} (h : A₁ = A₂)
    (r : R₀) : (Subalgebra.equivOfEq A₁ A₂ h).toRingEquiv (algebraMap R₀ A₁ r) = algebraMap R₀ A₂ r := by
  rfl

theorem blowupChart_models_eq' {S₀ : Type u} [CommRing S₀] (J : Ideal S₀) (j : S₀) :
    Desingularization.FunctorialResolution.normalizedBlowupChart J j = Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra J j := rfl

theorem mem_map_of_eq {R R' : Type u} [CommRing R] [CommRing R'] (f : R →+* R') {I : Ideal R} {a : R} {b : R'}
    (h : f a = b) (ha : a ∈ I) : b ∈ I.map f := by
  subst h
  exact Ideal.mem_map_of_mem f ha

theorem mem_comap_of_eq {R R' : Type u} [CommRing R] [CommRing R'] (f : R →+* R') {I : Ideal R'} {a : R} {b : R'}
    (h : b = f a) (hb : b ∈ I) : a ∈ I.comap f := by
  subst h
  exact Ideal.mem_comap.mpr hb

end

section

variable {S R R' R'' : Type u} [CommSemiring S] [CommRing R] [CommRing R'] [CommRing R'']

def HasCommonLocalization (f : S →+* R) (f' : S →+* R') (t : R) (t' : R') (𝔭 : Ideal R) : Prop :=
  ∃ (Z : Type u) (_ : CommRing Z) (α : R →+* Z) (α' : R' →+* Z) (u : R) (u' : R'), u ∉ 𝔭 ∧
    (letI := α.toAlgebra; IsLocalization.Away u Z) ∧ (letI := α'.toAlgebra; IsLocalization.Away u' Z) ∧
    α.comp f = α'.comp f' ∧ α t = α' t'

theorem hasCommonLocalization_trans {f : S →+* R} {f' : S →+* R'} {f'' : S →+* R''} {t : R} {t' : R'} {t'' : R''} {𝔭 : Ideal R}
    (hp : 𝔭.IsPrime) {Z₁ : Type u} [CommRing Z₁] (α₁ : R →+* Z₁) (α₁' : R' →+* Z₁) (u : R) (u' : R')
    (hu : u ∉ 𝔭) (hZ : letI := α₁.toAlgebra; IsLocalization.Away u Z₁)
    (hZ' : letI := α₁'.toAlgebra; IsLocalization.Away u' Z₁)
    (hc : α₁.comp f = α₁'.comp f') (ht : α₁ t = α₁' t')
    (h2 : HasCommonLocalization f' f'' t' t'' (Ideal.comap α₁' (Ideal.map α₁ 𝔭))) : HasCommonLocalization f f'' t t'' 𝔭 := by
  obtain ⟨Z₂, _, β', β'', v', v'', hv', hZ₂, hZ₂', hc₂, ht₂⟩ := h2
  letI iR : Algebra R Z₁ := α₁.toAlgebra
  letI iR' : Algebra R' Z₁ := α₁'.toAlgebra
  letI jR' : Algebra R' Z₂ := β'.toAlgebra
  letI jR'' : Algebra R'' Z₂ := β''.toAlgebra
  haveI : IsLocalization.Away u Z₁ := hZ
  haveI : IsLocalization.Away u' Z₁ := hZ'
  haveI : IsLocalization.Away v' Z₂ := hZ₂
  haveI : IsLocalization.Away v'' Z₂ := hZ₂'
  let T := Localization.Away (algebraMap R' Z₁ v')
  have hunit : IsUnit (algebraMap R' T v') :=
    IsLocalization.Away.algebraMap_isUnit (S := T) (algebraMap R' Z₁ v')
  letI kZ₂ : Algebra Z₂ T := (IsLocalization.Away.lift v' hunit).toAlgebra
  haveI : IsScalarTower R' Z₂ T :=
    IsScalarTower.of_algebraMap_eq (fun x => (IsLocalization.Away.lift_eq v' hunit x).symm)
  haveI : IsLocalization.Away (algebraMap R' Z₂ u') T := IsLocalization.Away.commutes Z₂ Z₁ T v' u'
  letI kR'' : Algebra R'' T := ((algebraMap Z₂ T).comp (algebraMap R'' Z₂)).toAlgebra
  haveI : IsScalarTower R'' Z₂ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨b, hb⟩ : ∃ b, Associated (algebraMap R'' Z₂ b) (algebraMap R' Z₂ u') :=
    ⟨_, IsLocalization.Away.associated_sec_fst v'' _⟩
  have h3 : IsLocalization.Away (v'' * b) T := IsLocalization.Away.mul_of_associated v'' b _ hb
  obtain ⟨w, hw⟩ : ∃ w, Associated (algebraMap R Z₁ w) (algebraMap R' Z₁ v') :=
    ⟨_, IsLocalization.Away.associated_sec_fst u _⟩
  have h4 : IsLocalization.Away (u * w) T := IsLocalization.Away.mul_of_associated u w _ hw
  have hw𝔭 : w ∉ 𝔭 := by
    intro hw'
    apply hv'
    obtain ⟨c, hc'⟩ := hw
    show algebraMap R' Z₁ v' ∈ Ideal.map (algebraMap R Z₁) 𝔭
    rw [← hc']
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hw')
  refine ⟨T, inferInstance, algebraMap R T, algebraMap R'' T, u * w, v'' * b,
    fun h => (hp.mem_or_mem h).elim hu hw𝔭, ?_, h3, ?_, ?_⟩
  · rw [show (algebraMap R T).toAlgebra = (inferInstance : Algebra R T) from
      Algebra.algebra_ext _ _ fun _ => rfl]
    exact h4
  · ext x
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R Z₁ T]
    show algebraMap Z₁ T (α₁ (f x)) = algebraMap Z₂ T (β'' (f'' x))
    rw [← RingHom.comp_apply α₁, hc, ← RingHom.comp_apply β'', ← hc₂, RingHom.comp_apply,
      RingHom.comp_apply]
    exact ((IsLocalization.Away.lift_eq v' hunit _).trans (IsScalarTower.algebraMap_apply R' Z₁ T _)).symm
  · rw [IsScalarTower.algebraMap_apply R Z₁ T]
    show algebraMap Z₁ T (α₁ t) = algebraMap Z₂ T (β'' t'')
    rw [ht, ← ht₂]
    exact ((IsLocalization.Away.lift_eq v' hunit _).trans (IsScalarTower.algebraMap_apply R' Z₁ T _)).symm

theorem hasCommonLocalization_of_localization {f : S →+* R} {f' : S →+* R'} {t : R} {t' : R'} {𝔭 : Ideal R} (α : R →+* R') (u : R)
    (hu : u ∉ 𝔭) (hα : letI := α.toAlgebra; IsLocalization.Away u R') (hc : α.comp f = f') (ht : α t = t') :
    HasCommonLocalization f f' t t' 𝔭 := by
  refine ⟨R', inferInstance, α, RingHom.id R', u, 1, hu, hα, ?_, ?_, ?_⟩
  · letI := (RingHom.id R').toAlgebra
    exact IsLocalization.away_of_isUnit_of_bijective R' isUnit_one Function.bijective_id
  · rw [hc, RingHom.id_comp]
  · exact ht

theorem exists_away_equiv_of_hasCommonLocalization {f : S →+* R} {f' : S →+* R'} {t : R} {t' : R'} {𝔭 : Ideal R} (h : HasCommonLocalization f f' t t' 𝔭) :
    ∃ (u : R) (u' : R') (Φ : Localization.Away u ≃+* Localization.Away u'), u ∉ 𝔭 ∧
      (∀ x : S, Φ (algebraMap R _ (f x)) = algebraMap R' _ (f' x)) ∧
      Φ (algebraMap R _ t) = algebraMap R' _ t' := by
  obtain ⟨Z, _, α, α', u, u', hu, hZ, hZ', hc, ht⟩ := h
  letI := α.toAlgebra
  letI := α'.toAlgebra
  haveI : IsLocalization.Away u Z := hZ
  haveI : IsLocalization.Away u' Z := hZ'
  let e₁ := IsLocalization.algEquiv (Submonoid.powers u) (Localization.Away u) Z
  let e₂ := IsLocalization.algEquiv (Submonoid.powers u') (Localization.Away u') Z
  refine ⟨u, u', e₁.toRingEquiv.trans e₂.symm.toRingEquiv, hu, fun x => ?_, ?_⟩
  · show e₂.symm (e₁ (algebraMap R _ (f x))) = _
    rw [AlgEquiv.commutes, AlgEquiv.symm_apply_eq, AlgEquiv.commutes]
    exact RingHom.congr_fun hc x
  · show e₂.symm (e₁ (algebraMap R _ t)) = _
    rw [AlgEquiv.commutes, AlgEquiv.symm_apply_eq, AlgEquiv.commutes]
    exact ht

theorem hasCommonLocalization_refl (f : S →+* R) (t : R) {𝔭 : Ideal R} (h𝔭 : (1 : R) ∉ 𝔭) : HasCommonLocalization f f t t 𝔭 := by
  refine hasCommonLocalization_of_localization (RingHom.id R) 1 h𝔭 ?_ (RingHom.id_comp f) rfl
  letI := (RingHom.id R).toAlgebra
  exact IsLocalization.away_of_isUnit_of_bijective R isUnit_one Function.bijective_id

theorem hasCommonLocalization_of_away {f : S →+* R} {f' : S →+* R'} {f'' : S →+* R''} {t : R} {t' : R'} {t'' : R''} {𝔭 : Ideal R}
    (hp : 𝔭.IsPrime) (α : R →+* R') (u : R) (hu : u ∉ 𝔭) (hα : letI := α.toAlgebra; IsLocalization.Away u R')
    (hc : α.comp f = f') (ht : α t = t') (h2 : HasCommonLocalization f' f'' t' t'' (Ideal.map α 𝔭)) : HasCommonLocalization f f'' t t'' 𝔭 := by
  refine hasCommonLocalization_trans (f' := f') (t' := t') hp α (RingHom.id R') u 1 hu hα ?_ ?_ ?_ ?_
  · letI := (RingHom.id R').toAlgebra
    exact IsLocalization.away_of_isUnit_of_bijective R' isUnit_one Function.bijective_id
  · rw [hc, RingHom.id_comp]
  · exact ht
  · rwa [Ideal.comap_id]

theorem hasCommonLocalization_of_away_symm {f : S →+* R} {f' : S →+* R'} {f'' : S →+* R''} {t : R} {t' : R'} {t'' : R''} {𝔭 : Ideal R}
    (hp : 𝔭.IsPrime) (α' : R' →+* R) (u' : R') (hα : letI := α'.toAlgebra; IsLocalization.Away u' R)
    (hc : f = α'.comp f') (ht : t = α' t') (h2 : HasCommonLocalization f' f'' t' t'' (Ideal.comap α' 𝔭)) : HasCommonLocalization f f'' t t'' 𝔭 := by
  refine hasCommonLocalization_trans (f' := f') (t' := t') hp (RingHom.id R) α' 1 u'
    (fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h)) ?_ hα ?_ ?_ ?_
  · letI := (RingHom.id R).toAlgebra
    exact IsLocalization.away_of_isUnit_of_bijective R isUnit_one Function.bijective_id
  · rw [RingHom.id_comp]; exact hc
  · exact ht
  · rwa [Ideal.map_id]

theorem hasCommonLocalization_of_ringEquiv {f : S →+* R} {f' : S →+* R'} {f'' : S →+* R''} {t : R} {t' : R'} {t'' : R''} {𝔭 : Ideal R}
    (hp : 𝔭.IsPrime) (e : R ≃+* R') (hc : (e : R →+* R').comp f = f') (ht : e t = t')
    (h2 : HasCommonLocalization f' f'' t' t'' (Ideal.map (e : R →+* R') 𝔭)) : HasCommonLocalization f f'' t t'' 𝔭 := by
  refine hasCommonLocalization_trans (f' := f') (t' := t') hp (e : R →+* R') (RingHom.id R') 1 1
    (fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h)) ?_ ?_ ?_ ?_ ?_
  · letI := (e : R →+* R').toAlgebra
    exact IsLocalization.away_of_isUnit_of_bijective R' isUnit_one e.bijective
  · letI := (RingHom.id R').toAlgebra
    exact IsLocalization.away_of_isUnit_of_bijective R' isUnit_one Function.bijective_id
  · rw [hc, RingHom.id_comp]
  · exact ht
  · rwa [Ideal.comap_id]

theorem hasCommonLocalization_of_overlap {R₀ : Type u} [CommRing R₀] (I : Ideal R₀) {a b : R₀} (x : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I a)
    (x' : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I b) (Φ : Localization.Away x ≃ₐ[R₀] Localization.Away x')
    (g : S →+* R₀) (t₀ : R₀) {f'' : S →+* R''} {t'' : R''} {𝔭 : Ideal (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I a)} (hp : 𝔭.IsPrime)
    (hx𝔭 : x ∉ 𝔭)
    (cont : HasCommonLocalization ((algebraMap R₀ (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I b)).comp g) f'' (algebraMap R₀ _ t₀) t''
        (Ideal.comap (algebraMap (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I b) (Localization.Away x'))
          (Ideal.map ((Φ : Localization.Away x →+* Localization.Away x').comp
            (algebraMap (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I a) (Localization.Away x))) 𝔭))) :
    HasCommonLocalization ((algebraMap R₀ (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I a)).comp g) f'' (algebraMap R₀ _ t₀) t'' 𝔭 := by
  refine hasCommonLocalization_trans hp ((Φ : Localization.Away x →+* Localization.Away x').comp
    (algebraMap (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I a) (Localization.Away x))) (algebraMap (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I b) (Localization.Away x')) x x' hx𝔭 ?_ ?_ ?_ ?_ cont
  · exact (IsLocalization.isLocalization_iff_of_ringEquiv (Submonoid.powers x) Φ.toRingEquiv).mp inferInstance
  · exact (IsLocalization.isLocalization_iff_of_ringEquiv (Submonoid.powers x') (RingEquiv.refl (Localization.Away x'))).mp inferInstance
  · ext s
    exact overlap_equiv_algebraMap x x' Φ (g s)
  · exact overlap_equiv_algebraMap x x' Φ t₀

theorem hasCommonLocalization_of_ringEquiv_comap {f : S →+* R} {f' : S →+* R'} {f'' : S →+* R''} {t : R} {t' : R'} {t'' : R''} {𝔭 : Ideal R}
    (hp : 𝔭.IsPrime) (e : R ≃+* R') (hc : (e : R →+* R').comp f = f') (ht : e t = t')
    (h2 : HasCommonLocalization f' f'' t' t'' (Ideal.comap (e.symm : R' →+* R) 𝔭)) : HasCommonLocalization f f'' t t'' 𝔭 := by
  refine hasCommonLocalization_of_ringEquiv hp e hc ht ?_
  rwa [Ideal.comap_coe, Ideal.comap_symm] at h2

theorem equivOfEq_comp_algebraMap {R₀ L : Type u} [CommRing R₀] [CommRing L] [Algebra R₀ L] {A₁ A₂ : Subalgebra R₀ L} (h : A₁ = A₂)
    (g : S →+* R₀) : ((Subalgebra.equivOfEq A₁ A₂ h).toRingEquiv : A₁ →+* A₂).comp ((algebraMap R₀ A₁).comp g) =
      (algebraMap R₀ A₂).comp g := by
  exact RingHom.ext fun x => equivOfEq_algebraMap h (g x)

theorem transfer_roof_between_chart_models {S' S₀ : Type u} [CommSemiring S'] [CommRing S₀] (J : Ideal S₀) (j : S₀) (g : S' →+* S₀)
    (𝔭 : Ideal (Desingularization.FunctorialResolution.normalizedBlowupChart J j)) (hp : 𝔭.IsPrime) :
    ∃ 𝔭₀ : Ideal (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra J j), 𝔭₀.IsPrime ∧
      (∀ x : S₀, algebraMap S₀ (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra J j) x ∈ 𝔭₀ ↔ algebraMap S₀ (Desingularization.FunctorialResolution.normalizedBlowupChart J j) x ∈ 𝔭) ∧
      ∀ (R'' : Type u) [CommRing R''] (f'' : S' →+* R'') (t : S₀) (t'' : R''),
        HasCommonLocalization ((algebraMap S₀ (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra J j)).comp g) f'' (algebraMap S₀ _ t) t'' 𝔭₀ →
        HasCommonLocalization ((algebraMap S₀ (Desingularization.FunctorialResolution.normalizedBlowupChart J j)).comp g) f'' (algebraMap S₀ _ t) t'' 𝔭 := by
  exact ⟨𝔭, hp, fun _ => Iff.rfl, fun _ _ _ _ _ h => h⟩

theorem exists_prime_on_overlap {R₀ : Type u} [CommRing R₀] (I : Ideal R₀) {a b : R₀} (x : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I a)
    (x' : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I b) (Φ : Localization.Away x ≃ₐ[R₀] Localization.Away x')
    (𝔭 : Ideal (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I a)) (hp : 𝔭.IsPrime) (hx𝔭 : x ∉ 𝔭) :
    ∃ 𝔭' : Ideal (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I b), 𝔭'.IsPrime ∧
      (∀ r : R₀, algebraMap R₀ (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I a) r ∈ 𝔭 → algebraMap R₀ (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I b) r ∈ 𝔭') ∧
      ∀ (S' R'' : Type u) [CommSemiring S'] [CommRing R''] (g : S' →+* R₀) (t₀ : R₀) (f'' : S' →+* R'') (t'' : R''),
        HasCommonLocalization ((algebraMap R₀ (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I b)).comp g) f'' (algebraMap R₀ _ t₀) t'' 𝔭' →
        HasCommonLocalization ((algebraMap R₀ (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I a)).comp g) f'' (algebraMap R₀ _ t₀) t'' 𝔭 := by
  have hmap : (Ideal.map (algebraMap (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I a) (Localization.Away x)) 𝔭).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers x) _ 𝔭 hp
      ((Ideal.disjoint_powers_iff_notMem_of_isPrime x).mpr hx𝔭)
  have hΦ : (Ideal.map (Φ : Localization.Away x →+* Localization.Away x')
      (Ideal.map (algebraMap (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I a) (Localization.Away x)) 𝔭)).IsPrime :=
    Ideal.map_isPrime_of_equiv Φ
  refine ⟨Ideal.comap (algebraMap (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I b) (Localization.Away x'))
    (Ideal.map ((Φ : Localization.Away x →+* Localization.Away x').comp
      (algebraMap (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I a) (Localization.Away x))) 𝔭), ?_, ?_, ?_⟩
  · rw [← Ideal.map_map]
    exact Ideal.comap_isPrime _ _
  · intro r hr
    exact mem_comap_of_eq _ (overlap_equiv_algebraMap x x' Φ r) (Ideal.mem_map_of_mem _ hr)
  · intro S' R'' _ _ g t₀ f'' t'' h
    exact hasCommonLocalization_of_overlap I x x' Φ g t₀ hp hx𝔭 h

end

section

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.ChainConstruction Polynomial

attribute [local instance] Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]

theorem blowupChart_models_eq {S : Type u} [CommRing S] (J : Ideal S) (j : S) :
    Desingularization.FunctorialResolution.normalizedBlowupChart J j = Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra J j := rfl

theorem homogeneousElement_congr (Q : BigradedData A K) {ν ν' : ℕ × ℕ} (hν : ν = ν') {x : K} (h : x ∈ Q.piece ν) (h' : x ∈ Q.piece ν') :
    Q.generator h = Q.generator h' := by
  subst hν
  rfl

private theorem generator_step_mul_eq_aux (Q : BigradedData A K) {n' : ℕ} {m₂ : K} (h₂ : m₂ ∈ Q.piece (0, n' + 1))
    {a b : ℕ} {x : K} (hx : x ∈ Q.piece (a, b + 1)) :
    Q.generator (Q.piece_step a b hx) * Q.generator h₂ = Q.generator hx * Q.generator (Q.piece_step 0 n' h₂) := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, BigradedData.generator, bigradedMonomial, AddMonoidAlgebra.single_mul_single]
  congr 1
  ext <;> simp <;> omega

theorem homogeneousElement_shift_chart (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
    {a b : ℕ} {x : K} (hx : x ∈ Q.piece (a, b + 1)) :
    algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (Q.piece_step a b hx)) =
      algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx) * Q.chartParameter h₁ h₂ := by
  have hT : Q.chartParameter h₁ h₂ = algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) *
      IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂) := rfl
  have hu := IsLocalization.Away.mul_invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)
  have key := congrArg (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)) (generator_step_mul_eq_aux Q h₂ hx)
  simp only [map_mul] at key hu
  rw [hT, map_mul]
  linear_combination (-(algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (Q.piece_step a b hx)))) * hu +
    (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) * key

theorem chartTransition_isLocalization (Q : BigradedData A K) {n₁ n₁' n₂ n₂' : ℕ} {a₁ a₂ b₁ b₂ : K} (h₁ : a₁ ∈ Q.piece (n₁ + 1, 0))
    (h₂ : a₂ ∈ Q.piece (0, n₁' + 1)) (h₁' : b₁ ∈ Q.piece (n₂ + 1, 0)) (h₂' : b₂ ∈ Q.piece (0, n₂' + 1)) :
    letI := (Desingularization.FunctorialResolution.NormalizedChartCompatibility.toChartOverlap Q h₁ h₂ h₁' h₂').toAlgebra
    IsLocalization.Away (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁' * Q.generator h₂'))
      (Desingularization.FunctorialResolution.NormalizedChartCompatibility.ChartOverlap Q h₁ h₂ h₁' h₂') := by
  letI := (Desingularization.FunctorialResolution.NormalizedChartCompatibility.toChartOverlap Q h₁ h₂ h₁' h₂').toAlgebra
  haveI : IsScalarTower Q.bigradedAlgebra (Q.Chart h₁ h₂)
      (Desingularization.FunctorialResolution.NormalizedChartCompatibility.ChartOverlap Q h₁ h₂ h₁' h₂') :=
    IsScalarTower.of_algebraMap_eq fun s =>
      (Desingularization.FunctorialResolution.NormalizedChartCompatibility.toChartOverlap_algebraMap_eq Q h₁ h₂ h₁' h₂' s).symm
  exact IsLocalization.Away.commutes (Q.Chart h₁ h₂) (Q.Chart h₁' h₂')
    (Desingularization.FunctorialResolution.NormalizedChartCompatibility.ChartOverlap Q h₁ h₂ h₁' h₂')
    (Q.generator h₁ * Q.generator h₂) (Q.generator h₁' * Q.generator h₂')

theorem fittingIdeal_congr_parameter {B : Type u} [CommRing B] [Algebra k B] {T T' : B} (h : T = T') (j : ℕ) :
    (letI := polynomialAlgebraOf (k := k) T; fittingIdeal B (KaehlerDifferential k[X] B) j) =
      (letI := polynomialAlgebraOf (k := k) T'; fittingIdeal B (KaehlerDifferential k[X] B) j) := by
  subst h
  rfl

theorem tubeFittingIdeal_eq [PerfectField k] [IsLocalization (nonZeroDivisors A) K] (hft : Algebra.FiniteType k A)
    (hred : IsReduced A) (𝔠 IS : Ideal A) (Q : BigradedData A K) (hR : IsReesData Q 𝔠 IS) (s : Finset ℕ) (e : ℕ → K)
    (hD : IsDimensionDecomposition k Q s e) {a' b' : ℕ} {x₁ x₂ : K} (w₁ : x₁ ∈ Q.piece (a' + 1, 0)) (w₂ : x₂ ∈ Q.piece (0, b' + 1))
    (F : GenericallySmoothFamily k (Q.Chart w₁ w₂)) (hFT : F.parameter = Q.chartParameter w₁ w₂) :
    weightedFittingIdeal k Q w₁ w₂ s e = (letI := polynomialAlgebraOf (k := k) F.parameter
      Ideal.span {F.parameter} * fittingIdeal (Q.Chart w₁ w₂) (KaehlerDifferential k[X] (Q.Chart w₁ w₂)) F.relativeDimension) := by
  revert hFT
  obtain ⟨p, r, fe, hCred, hnzd, hfin, -, hrank, hpow⟩ := F
  intro hFT
  simp only at hFT ⊢
  subst hFT
  have hfacts := NormalizedChartIdeals.chartFittingIdeal_idempotent_facts k hft hred 𝔠 IS Q hR s e hD w₁ w₂
  have hlow := (NormalizedChartIdeals.fitting_idempotent_facts_of_localization (k := k) (RingHom.id (Q.Chart w₁ w₂))
    (fun _ => rfl) (Q.chartParameter w₁ w₂) 1 (Q.chartParameter w₁ w₂) rfl rfl (IsIdempotentElem.one) hnzd
    (IsLocalization.away_of_isUnit_of_bijective _ isUnit_one Function.bijective_id) hfin r hrank).1
  set ε : ℕ → Q.Chart w₁ w₂ := fun D => algebraMap Q.bigradedAlgebra (Q.Chart w₁ w₂) (degreeZeroElement Q (e D)) with hεdef
  have hε : ∀ D ∈ s, D ≠ r → ε D = 0 := by
    intro D hDs hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨N, hN⟩ := (hfacts D hDs).2 D le_rfl
      have h0 : ε D * Q.chartParameter w₁ w₂ ^ N = 0 := by
        simpa using hlow D hlt _ hN
      exact (mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem hnzd N)).mp h0
    · have h0 : ε D * Q.chartParameter w₁ w₂ ^ fe = 0 := (hfacts D hDs).1 r hgt _ hpow
      exact (mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem hnzd fe)).mp h0
  have hsum : ∑ D ∈ s, ε D = 1 := by
    simp only [hεdef, ← map_sum, NormalizedChartIdeals.sum_degreeZeroElem_eq_one (k := k) hD, map_one]
  unfold weightedFittingIdeal
  by_cases hr : r ∈ s
  · have hε1 : ε r = 1 := by
      rw [← hsum, Finset.sum_eq_single r (fun D hDs hne => hε D hDs hne) (fun h => absurd hr h)]
    rw [Finset.sum_eq_single r (fun D hDs hne => by
        show Ideal.span {ε D} * _ = ⊥
        rw [hε D hDs hne, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.bot_mul]) (fun h => absurd hr h)]
    show Ideal.span {ε r} * _ = _
    rw [hε1, Ideal.span_singleton_one, Ideal.top_mul]
    rfl
  · have h10 : (1 : Q.Chart w₁ w₂) = 0 := by
      rw [← hsum]
      exact Finset.sum_eq_zero fun D hDs => hε D hDs fun h => hr (h ▸ hDs)
    haveI := subsingleton_of_zero_eq_one h10.symm
    exact Subsingleton.elim _ _

theorem exists_jet_generators_not_mem_prime {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) (T6 : S.TubeCover)
    {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
    {R : Type u} [CommRing R] (φ : Q.Chart h₁ h₂ →+* R) (𝔭 : Ideal R) (hp : 𝔭.IsPrime)
    (hT : φ (Q.chartParameter h₁ h₂) ∈ 𝔭) :
    ∃ (i j : Fin S.jetData.rank) (a' b' : ℕ) (hi : S.jetData.degree i = (a' + 1, 0)) (hj : S.jetData.degree j = (0, b' + 1)),
      φ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (S.isJetOf.1 i))) ∉ 𝔭 ∧
      φ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (S.isJetOf.1 j))) ∉ 𝔭 := by
  let f : Q.Chart h₁ h₂ →+* 𝔭.ResidueField := (algebraMap R 𝔭.ResidueField).comp φ
  have hP : (JetSetup.pointOfChart h₁ h₂ f).HasParameter 0 :=
    JetSetup.pointOfChart_isParameter h₁ h₂ f 0 (by
      simpa [f] using (Ideal.algebraMap_residueField_eq_zero (I := 𝔭)).mpr hT)
  obtain ⟨i, j, a', b', hi, hj, hne₁, hne₂⟩ := T6.cover 𝔭.ResidueField _ hP
  refine ⟨i, j, a', b', hi, hj, fun hmem => hne₁ ?_, fun hmem => hne₂ ?_⟩
  · rw [JetSetup.pointOfChart_eval]
    exact (Ideal.algebraMap_residueField_eq_zero (I := 𝔭)).mpr hmem
  · rw [JetSetup.pointOfChart_eval]
    exact (Ideal.algebraMap_residueField_eq_zero (I := 𝔭)).mpr hmem

end

attribute [local irreducible] Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.bigradedAlgebra

noncomputable abbrev chartTransitionAlgebra {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) {n₁ n₁' n₂ n₂' : ℕ}
    {a₁ a₂ b₁ b₂ : K} (h₁ : a₁ ∈ Q.piece (n₁ + 1, 0)) (h₂ : a₂ ∈ Q.piece (0, n₁' + 1)) (h₁' : b₁ ∈ Q.piece (n₂ + 1, 0))
    (h₂' : b₂ ∈ Q.piece (0, n₂' + 1)) : Algebra (Q.Chart h₁ h₂) (Desingularization.FunctorialResolution.NormalizedChartCompatibility.ChartOverlap Q h₁ h₂ h₁' h₂') :=
  (Desingularization.FunctorialResolution.NormalizedChartCompatibility.toChartOverlap Q h₁ h₂ h₁' h₂').toAlgebra

attribute [local instance] chartTransitionAlgebra

section

open Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

variable {S C1 C2 Ct : Type u} [CommSemiring S] [CommRing C1] [CommRing C2] [CommRing Ct]
  [Algebra S C1] [Algebra S C2] [iC1 : Algebra C1 Ct] [iC2 : Algebra C2 Ct]

theorem exists_roof_from_overlap_chart (hO : Desingularization.FunctorialResolution.ProofSteps.NormalizedChartsAgreeOnOverlaps.{u}) (u2 : C2) [IsLocalization.Away u2 Ct]
    (J : Ideal C2) (T2 : C2) (P : C2 → Prop)
    (hT0 : ∀ t ∈ J, ∀ 𝔭₁ : Ideal (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J t), 𝔭₁.IsPrime → algebraMap C2 (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J t) T2 ∈ 𝔭₁ →
      ∃ y, P y ∧ y ∈ J ∧ ∃ hx : algebraMap C2 (Localization.Away t) y * IsLocalization.Away.invSelf t ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupChart J t,
        (⟨_, hx⟩ : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart J t) ∉ 𝔭₁)
    (I₂ : Ideal Ct) (hI₂ : I₂ = J.map (algebraMap C2 Ct)) (j' : Ct) (hj' : j' ∈ I₂)
    (𝔭 : Ideal (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I₂ j')) (hp : 𝔭.IsPrime)
    (hT : algebraMap Ct (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I₂ j') (algebraMap C2 Ct T2) ∈ 𝔭) :
    ∃ y, P y ∧ y ∈ J ∧ HasCommonLocalization ((algebraMap Ct (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I₂ j')).comp ((algebraMap C2 Ct).comp (algebraMap S C2)))
      ((algebraMap C2 (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J y)).comp (algebraMap S C2)) (algebraMap Ct (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I₂ j') (algebraMap C2 Ct T2))
      (algebraMap C2 (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J y) T2) 𝔭 := by
  subst hI₂
  
  obtain ⟨t, ht, hxt⟩ := exists_generator_not_mem (algebraMap C2 Ct) J j' hj' 𝔭
    (fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h))
  have htI : algebraMap C2 Ct t ∈ J.map (algebraMap C2 Ct) := Ideal.mem_map_of_mem _ ht
  obtain ⟨Φ⟩ := hO Ct (J.map (algebraMap C2 Ct)) j' (algebraMap C2 Ct t) hj' htI
    ⟨_, mem_blowupChart_of_mem (J.map (algebraMap C2 Ct)) j' htI⟩
    ⟨_, mem_blowupChart_of_mem (J.map (algebraMap C2 Ct)) (algebraMap C2 Ct t) hj'⟩ rfl rfl
  obtain ⟨𝔭', hp', hmem, htr⟩ := exists_prime_on_overlap (J.map (algebraMap C2 Ct)) _ _ Φ 𝔭 hp hxt
  
  obtain ⟨α, hloc, hα⟩ := exists_blowupChart_base_change (R₀' := Ct) u2 J t
  have hαa : ∀ r : C2, α (algebraMap C2 _ r) = algebraMap Ct _ (algebraMap C2 Ct r) :=
    blowupChart_map_algebraMap α hα
  set 𝔭₁ : Ideal (normalizedBlowupChartSubalgebra J t) := Ideal.comap α 𝔭' with h𝔭₁
  have hp₁ : 𝔭₁.IsPrime := Ideal.comap_isPrime α 𝔭'
  have hT₁ : algebraMap C2 (normalizedBlowupChartSubalgebra J t) T2 ∈ 𝔭₁ := by
    rw [h𝔭₁, Ideal.mem_comap, hαa]
    exact hmem _ hT
  obtain ⟨y, hPy, hyJ, hx, hxn⟩ := hT0 t ht 𝔭₁ hp₁ hT₁
  refine ⟨y, hPy, hyJ, ?_⟩
  
  obtain ⟨Ψ⟩ := hO C2 J t y ht hyJ ⟨_, hx⟩ ⟨_, mem_blowupChart_of_mem J y ht⟩ rfl rfl
  obtain ⟨𝔭'', hp'', -, htr'⟩ := exists_prime_on_overlap J _ _ Ψ 𝔭₁ hp₁ hxn
  have h₁ := htr' S (normalizedBlowupChartSubalgebra J y) (algebraMap S C2) T2
    ((algebraMap C2 (normalizedBlowupChartSubalgebra J y)).comp (algebraMap S C2))
    (algebraMap C2 (normalizedBlowupChartSubalgebra J y) T2)
    (hasCommonLocalization_refl _ _ (fun h => hp''.ne_top ((Ideal.eq_top_iff_one _).2 h)))
  have h₂ : HasCommonLocalization
      ((algebraMap Ct (normalizedBlowupChartSubalgebra (J.map (algebraMap C2 Ct)) (algebraMap C2 Ct t))).comp
        ((algebraMap C2 Ct).comp (algebraMap S C2)))
      ((algebraMap C2 (normalizedBlowupChartSubalgebra J y)).comp (algebraMap S C2))
      (algebraMap Ct _ (algebraMap C2 Ct T2)) (algebraMap C2 (normalizedBlowupChartSubalgebra J y) T2) 𝔭' := by
    refine hasCommonLocalization_of_away_symm hp' α (algebraMap C2 _ u2) hloc ?_ ?_ h₁
    · ext r
      simp [hαa]
    · exact (hαa T2).symm
  exact htr S _ ((algebraMap C2 Ct).comp (algebraMap S C2)) (algebraMap C2 Ct T2) _ _ h₂

theorem exists_roof_through_overlap (hO : Desingularization.FunctorialResolution.ProofSteps.NormalizedChartsAgreeOnOverlaps.{u}) (u1 : C1) (u2 : C2) [IsLocalization.Away u1 Ct]
    [IsLocalization.Away u2 Ct]
    (hSc : ∀ x : S, algebraMap C1 Ct (algebraMap S C1 x) = algebraMap C2 Ct (algebraMap S C2 x))
    (I : Ideal C1) (J : Ideal C2) (hIJ : I.map (algebraMap C1 Ct) = J.map (algebraMap C2 Ct))
    (T1 : C1) (T2 : C2) (hT12 : algebraMap C1 Ct T1 = algebraMap C2 Ct T2) (P : C2 → Prop)
    (hT0 : ∀ t ∈ J, ∀ 𝔭₁ : Ideal (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J t), 𝔭₁.IsPrime → algebraMap C2 (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J t) T2 ∈ 𝔭₁ →
      ∃ y, P y ∧ y ∈ J ∧ ∃ hx : algebraMap C2 (Localization.Away t) y * IsLocalization.Away.invSelf t ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupChart J t,
        (⟨_, hx⟩ : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart J t) ∉ 𝔭₁)
    (j₀ : C1) (hj₀ : j₀ ∈ I) (𝔭₀ : Ideal (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I j₀)) (hp₀ : 𝔭₀.IsPrime)
    (hT₀ : algebraMap C1 (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I j₀) T1 ∈ 𝔭₀) (hu₁ : algebraMap C1 (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I j₀) u1 ∉ 𝔭₀) :
    ∃ y, P y ∧ y ∈ J ∧ HasCommonLocalization ((algebraMap C1 (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I j₀)).comp (algebraMap S C1))
      ((algebraMap C2 (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J y)).comp (algebraMap S C2)) (algebraMap C1 (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I j₀) T1)
      (algebraMap C2 (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J y) T2) 𝔭₀ := by
  
  obtain ⟨α, hloc, hα⟩ := exists_blowupChart_base_change (R₀' := Ct) u1 I j₀
  have hαa : ∀ r : C1, α (algebraMap C1 _ r) = algebraMap Ct _ (algebraMap C1 Ct r) :=
    blowupChart_map_algebraMap α hα
  have hp : (Ideal.map α 𝔭₀).IsPrime := by
    letI := α.toAlgebra
    exact map_isPrime_of_away α _ hp₀ hu₁ hloc
  have hj : algebraMap C1 Ct j₀ ∈ I.map (algebraMap C1 Ct) := Ideal.mem_map_of_mem _ hj₀
  have hT : algebraMap Ct (normalizedBlowupChartSubalgebra (I.map (algebraMap C1 Ct)) (algebraMap C1 Ct j₀))
      (algebraMap C2 Ct T2) ∈ Ideal.map α 𝔭₀ :=
    mem_map_of_eq α ((hαa T1).trans (congrArg _ hT12)) hT₀
  obtain ⟨y, hPy, hyJ, hc⟩ := exists_roof_from_overlap_chart (S := S) hO u2 J T2 P hT0
    (I.map (algebraMap C1 Ct)) hIJ (algebraMap C1 Ct j₀) hj (Ideal.map α 𝔭₀) hp hT
  refine ⟨y, hPy, hyJ, ?_⟩
  refine hasCommonLocalization_of_away hp₀ α _ hu₁ hloc (f' := (algebraMap Ct (normalizedBlowupChartSubalgebra (I.map (algebraMap C1 Ct)) (algebraMap C1 Ct j₀))).comp ((algebraMap C2 Ct).comp (algebraMap S C2)))
    (t' := algebraMap Ct _ (algebraMap C2 Ct T2)) ?_ ?_ hc
  · refine RingHom.ext fun x => ?_
    exact (hαa (algebraMap S C1 x)).trans (congrArg _ (hSc x))
  · exact (hαa T1).trans (congrArg _ hT12)

end

section

open Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

theorem hasCommonLocalization_congr_chart {S R B : Type u} [CommSemiring S] [CommRing R] [CommRing B] {f : S →+* R} {t : R} {𝔭 : Ideal R}
    (g : S →+* B) (J : Ideal B) (T y y' : B) (hyy : y = y') (Ac : Subalgebra B (Localization.Away y'))
    (hA : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart J y' = Ac) (r : HasCommonLocalization f ((algebraMap B (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J y)).comp g) t (algebraMap B (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J y) T) 𝔭) :
    HasCommonLocalization f ((algebraMap B Ac).comp g) t (algebraMap B Ac T) 𝔭 := by
  subst hyy
  subst hA
  exact r

open Desingularization.FunctorialResolution.FormalTubes Polynomial

noncomputable abbrev chartFittingIdeal {k B : Type u} [Field k] [CommRing B] [Algebra k B] (F : GenericallySmoothFamily k B) : Ideal B :=
  letI := polynomialAlgebraOf (k := k) F.parameter
  Ideal.span {F.parameter} * fittingIdeal B (KaehlerDifferential k[X] B) F.relativeDimension

private theorem div_mem_normalizedBlowupChart_aux {B : Type u} [CommRing B] (J : Ideal B) (t y : B) (hy : y ∈ J) :
    algebraMap B (Localization.Away t) y * IsLocalization.Away.invSelf t ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupChart J t := by
  unfold _root_.Desingularization.FunctorialResolution.normalizedBlowupChart
  rw [Subalgebra.mem_restrictScalars]
  exact (integralClosure _ _).algebraMap_mem (⟨_, Algebra.subset_adjoin ⟨y, hy, rfl⟩⟩ : FormalTubes.blowupChart J t)

private theorem false_of_generators_mem_prime_aux {B : Type u} [CommRing B] (J : Ideal B) (t : B) (ht : t ∈ J)
    (𝔭₁ : Ideal (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J t)) (hp : 𝔭₁.IsPrime) (G : Set B)
    (hGJ : J ≤ Ideal.span G)
    (hG : ∀ x ∈ G, ∃ hx : algebraMap B (Localization.Away t) x * IsLocalization.Away.invSelf t ∈
      _root_.Desingularization.FunctorialResolution.normalizedBlowupChart J t,
        (⟨_, hx⟩ : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart J t) ∈ 𝔭₁) : False := by
  have key : ∀ z ∈ Ideal.span G, ∃ hx : algebraMap B (Localization.Away t) z * IsLocalization.Away.invSelf t ∈
      _root_.Desingularization.FunctorialResolution.normalizedBlowupChart J t,
        (⟨_, hx⟩ : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart J t) ∈ 𝔭₁ := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx => exact hG x hx
    | zero =>
      refine ⟨by simpa using (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J t).zero_mem, ?_⟩
      convert 𝔭₁.zero_mem using 1
      apply Subtype.ext
      simp
    | add x y _ _ ihx ihy =>
      obtain ⟨hx1, h1⟩ := ihx
      obtain ⟨hy1, h2⟩ := ihy
      have hs : algebraMap B (Localization.Away t) (x + y) * IsLocalization.Away.invSelf t =
          algebraMap B (Localization.Away t) x * IsLocalization.Away.invSelf t +
            algebraMap B (Localization.Away t) y * IsLocalization.Away.invSelf t := by
        rw [map_add, add_mul]
      refine ⟨hs ▸ (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J t).add_mem hx1 hy1, ?_⟩
      convert 𝔭₁.add_mem h1 h2 using 1
      apply Subtype.ext
      simp only [Subalgebra.coe_add]
      exact hs
    | smul c x _ ihx =>
      obtain ⟨hx1, h1⟩ := ihx
      have hs : algebraMap B (Localization.Away t) (c • x) * IsLocalization.Away.invSelf t =
          algebraMap B (Localization.Away t) c * (algebraMap B (Localization.Away t) x * IsLocalization.Away.invSelf t) := by
        rw [smul_eq_mul, map_mul, mul_assoc]
      refine ⟨hs ▸ (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J t).mul_mem
        ((_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J t).algebraMap_mem c) hx1, ?_⟩
      convert 𝔭₁.mul_mem_left (algebraMap B (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J t) c) h1 using 1
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
      exact hs
  obtain ⟨hx, h⟩ := key t (hGJ ht)
  apply hp.ne_top
  rw [Ideal.eq_top_iff_one]
  convert h using 1
  apply Subtype.ext
  simp [IsLocalization.Away.mul_invSelf]

theorem exists_fitting_generator_off_prime {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] (F : GenericallySmoothFamily k B)
    (E : EtaleCoordinateChart F A) (N : ℕ) (hN : F.fittingExponent < N) :
    ∀ t ∈ _root_.Desingularization.FunctorialResolution.TubeChartRoofs.chartFittingIdeal F, ∀ 𝔭₁ : Ideal (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.TubeChartRoofs.chartFittingIdeal F) t), 𝔭₁.IsPrime → algebraMap B (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.TubeChartRoofs.chartFittingIdeal F) t) F.parameter ∈ 𝔭₁ →
      ∃ y, (∃ (g : Fin E.codim → A) (Jm : Fin E.codim ↪ Fin E.numCoords), (∀ ι, g ι ∈ E.vanishingIdeal N) ∧ y = F.parameter * E.restriction (E.jacobianDet g Jm)) ∧
        y ∈ _root_.Desingularization.FunctorialResolution.TubeChartRoofs.chartFittingIdeal F ∧ ∃ hx : algebraMap B (Localization.Away t) y * IsLocalization.Away.invSelf t ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.TubeChartRoofs.chartFittingIdeal F) t,
          (⟨_, hx⟩ : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.TubeChartRoofs.chartFittingIdeal F) t) ∉ 𝔭₁ := by
  intro t ht 𝔭₁ hp hT
  by_contra hcon
  push Not at hcon
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hN
  have hfam := FittingPrimes.fittingIdeal_eq_sup_jacobianDets E hN
  have hJeq : _root_.Desingularization.FunctorialResolution.TubeChartRoofs.chartFittingIdeal F =
      Ideal.span {F.parameter} * FittingPrimes.familyFittingIdeal F := rfl
  have hTfe : F.parameter ^ (F.fittingExponent + 1) ∈ _root_.Desingularization.FunctorialResolution.TubeChartRoofs.chartFittingIdeal F := by
    rw [pow_succ', hJeq]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) F.parameter_pow_mem_fittingIdeal
  refine false_of_generators_mem_prime_aux _ t ht 𝔭₁ hp
    {x | (∃ (g : Fin E.codim → A) (Jm : Fin E.codim ↪ Fin E.numCoords), (∀ ι, g ι ∈ E.vanishingIdeal N) ∧
      x = F.parameter * E.restriction (E.jacobianDet g Jm)) ∨ x = F.parameter ^ (N + 1)} ?_ ?_
  · rw [hJeq, hfam, Ideal.mul_le]
    intro a ha b hb
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [mul_assoc]
    apply Ideal.mul_mem_left
    obtain ⟨b1, hb1, b2, hb2, rfl⟩ := Submodule.mem_sup.mp hb
    clear hb
    rw [mul_add]
    apply add_mem
    · induction hb1 using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨z, ⟨g, hg, Jm, rfl⟩, rfl⟩ := hx
        exact Ideal.subset_span (Or.inl ⟨g, Jm, hg, rfl⟩)
      | zero => simp
      | add x y _ _ ihx ihy => rw [mul_add]; exact add_mem ihx ihy
      | smul c x _ ihx =>
        rw [smul_eq_mul, mul_left_comm]
        exact Ideal.mul_mem_left _ _ ihx
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb2
      rw [mul_left_comm, ← pow_succ']
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl))
  · intro x hx
    rcases hx with ⟨g, Jm, hg, rfl⟩ | rfl
    · have hxJ : F.parameter * E.restriction (E.jacobianDet g Jm) ∈
          _root_.Desingularization.FunctorialResolution.TubeChartRoofs.chartFittingIdeal F := by
        rw [hJeq]
        refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ?_
        rw [hfam]
        exact Ideal.mem_sup_left (Ideal.subset_span ⟨_, ⟨g, hg, Jm, rfl⟩, rfl⟩)
      exact ⟨div_mem_normalizedBlowupChart_aux _ t _ hxJ, hcon _ ⟨g, Jm, hg, rfl⟩ hxJ _⟩
    · have hsplit : F.parameter ^ (N + 1) = F.parameter ^ (d + 1) * F.parameter ^ (F.fittingExponent + 1) := by
        rw [hd, ← pow_add]
        ring_nf
      have hxJ : F.parameter ^ (N + 1) ∈ _root_.Desingularization.FunctorialResolution.TubeChartRoofs.chartFittingIdeal F := by
        rw [hsplit]
        exact Ideal.mul_mem_left _ _ hTfe
      refine ⟨div_mem_normalizedBlowupChart_aux _ t _ hxJ, ?_⟩
      have hmem : algebraMap B (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart
            (_root_.Desingularization.FunctorialResolution.TubeChartRoofs.chartFittingIdeal F) t) (F.parameter ^ (d + 1)) *
          (⟨_, div_mem_normalizedBlowupChart_aux _ t _ hTfe⟩ : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart
            (_root_.Desingularization.FunctorialResolution.TubeChartRoofs.chartFittingIdeal F) t) ∈ 𝔭₁ := by
        apply Ideal.mul_mem_right
        rw [map_pow]
        exact Ideal.pow_mem_of_mem _ hT _ (Nat.succ_pos d)
      convert hmem using 1
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
      rw [hsplit, map_mul, mul_assoc]

end

section

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.ChainConstruction Polynomial

attribute [local instance] Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra Desingularization.FunctorialResolution.JetTubes.JetSetup.tubeRingAlgebra

theorem tubeChartLocalization_of_overlaps (hO : Desingularization.FunctorialResolution.ProofSteps.NormalizedChartsAgreeOnOverlaps.{u}) : Desingularization.FunctorialResolution.ChainConstruction.TubeChartLocalization.{u} := by
  unfold ChainConstruction.TubeChartLocalization
  intro k _ _ A K _ _ _ _ _ hft hred 𝔠 IS Q q m _ S T6 s e hR hD n n' m₁ m₂ h₁ h₂ j₀ hj₀ R toR 𝔭 hp hT
  have key := exists_jet_generators_not_mem_prime (R := ↥R) S T6 h₁ h₂ (algebraMap (Q.Chart h₁ h₂) R) 𝔭 hp hT
  obtain ⟨i, j, a', b', hi, hj, hgi, hgj⟩ := key
  have w₁ : S.jetElements i ∈ Q.piece (a' + 1, 0) := hi ▸ S.isJetOf.1 i
  have w₂ : S.jetElements j ∈ Q.piece (0, b' + 1) := hj ▸ S.isJetOf.1 j
  refine ⟨i, j, a', b', hi, hj, w₁, w₂, ?_⟩
  intro TA
  have hFT : TA.fiberData.parameter = Q.chartParameter w₁ w₂ := TA.fiberData_parameter
  have hfg : Q.bigradedAlgebra.FG := S.reesAlgebra_fg
  have hN : TA.fiberData.fittingExponent < S.tubeLevel := by
    have hc := S.consts
    unfold FormalTubes.AdmissibleExponents at hc
    rw [TA.fiberData_height]
    omega
  have hJ : weightedFittingIdeal k Q w₁ w₂ s e = chartFittingIdeal TA.fiberData :=
    tubeFittingIdeal_eq hft hred 𝔠 IS Q hR s e hD w₁ w₂ TA.fiberData hFT
  letI := chartTransition_isLocalization Q h₁ h₂ w₁ w₂
  have hu₁ : algebraMap (Q.Chart h₁ h₂) R
      (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator w₁ * Q.generator w₂)) ∉ 𝔭 := by
    rw [map_mul, map_mul]
    intro hmem
    rcases hp.mem_or_mem hmem with h | h
    · rw [homogeneousElement_congr Q hi (S.isJetOf.1 i) w₁] at hgi
      exact hgi h
    · rw [homogeneousElement_congr Q hj (S.isJetOf.1 j) w₂] at hgj
      exact hgj h
  have hroof := exists_roof_through_overlap (S := Q.bigradedAlgebra) (C1 := Q.Chart h₁ h₂) (C2 := Q.Chart w₁ w₂)
      (Ct := NormalizedChartCompatibility.ChartOverlap Q h₁ h₂ w₁ w₂) hO
      (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator w₁ * Q.generator w₂))
      (algebraMap Q.bigradedAlgebra (Q.Chart w₁ w₂) (Q.generator h₁ * Q.generator h₂))
      (fun x => NormalizedChartCompatibility.toChartOverlap_algebraMap Q h₁ h₂ w₁ w₂ x)
      (weightedFittingIdeal k Q h₁ h₂ s e) (chartFittingIdeal TA.fiberData)
      (by rw [← hJ]; exact NormalizedChartCompatibility.map_weightedFittingIdeal_toChartOverlap Q h₁ h₂ w₁ w₂ k hft hfg s e)
      (Q.chartParameter h₁ h₂) TA.fiberData.parameter
      (by rw [hFT]; exact NormalizedChartCompatibility.toChartOverlap_chartParameter Q h₁ h₂ w₁ w₂)
      (fun y => ∃ (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords), (∀ ι, g ι ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) ∧ y = TA.fiberData.parameter * TA.embeddingData.restriction (TA.embeddingData.jacobianDet g Jm))
      (exists_fitting_generator_off_prime TA.fiberData TA.embeddingData S.tubeLevel hN)
      j₀ hj₀ 𝔭 hp hT hu₁
  obtain ⟨y, ⟨g, Jm, hg, hy⟩, -, hcl⟩ := hroof
  have hcl' := hasCommonLocalization_congr_chart _ (chartFittingIdeal TA.fiberData) TA.fiberData.parameter y _ hy
    (TA.embeddingData.fittingChartAt g Jm)
    (fittingChart_eq_normalizedBlowupChart k _ TA.fiberData _ TA.embeddingData (TA.embeddingData.jacobianDet g Jm)).symm hcl
  refine ⟨g, Jm, hg, ?_⟩
  exact exists_away_equiv_of_hasCommonLocalization hcl'

end

end Desingularization.FunctorialResolution.TubeChartRoofs

namespace Desingularization.FunctorialResolution.ProofSteps

theorem tube_chart_localization : Desingularization.FunctorialResolution.ChainConstruction.TubeChartLocalization.{u} := by
  exact Desingularization.FunctorialResolution.TubeChartRoofs.tubeChartLocalization_of_overlaps normalized_charts_agree_on_overlaps

end Desingularization.FunctorialResolution.ProofSteps
