import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.JetsUnderEtaleNeighborhoods
import Desingularization.FunctorialResolution.KaehlerRank.DomainNeighbourhoods
import Desingularization.FunctorialResolution.SmoothLocus.SmoothNeighborhood
namespace Desingularization.FunctorialResolution.GoodSetups.EtaleNeighbourhoods
universe u

section

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.exists_etale_neighborhood : _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothNeighborhoodWithSection.{u} := by
  intro k _ _ A _ _ _ _ IS hIS
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨g, hg, d, t, hB⟩ := _root_.Desingularization.FunctorialResolution.SmoothLocus.smoothNeighborhoodOfPrime k A IS hIS
  have hB1 := (hB (Localization.Away g)).2
  set IS₁ := IS.map (algebraMap A (Localization.Away g)) with hIS₁
  have hdisj : Disjoint (Submonoid.powers g : Set A) IS := by
    rwa [Ideal.disjoint_powers_iff_notMem_of_isPrime]
  haveI hIS₁p : IS₁.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers g) _ IS hIS hdisj
  have hIS₁c : IS₁.comap (algebraMap A (Localization.Away g)) = IS :=
    IsLocalization.under_map_of_isPrime_disjoint (.powers g) _ hIS hdisj
  obtain ⟨A₀, _, _, _, _, hEt₀, μ, r, hμa, hker, hμr⟩ :=
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.exists_etale_retraction_neighborhood k (Localization.Away g) IS₁ d (fun i => algebraMap A (Localization.Away g) (t i)) hB1
  haveI := hEt₀
  set P₀ := IS₁.map (algebraMap (Localization.Away g) A₀) with hP₀
  have hmem : ∀ a : A₀, a ∈ P₀ ↔ μ a = 0 := fun a => by rw [← hker, RingHom.mem_ker]
  haveI hP₀p : P₀.IsPrime := by
    have h0 : (RingHom.ker μ).IsPrime := RingHom.ker_isPrime μ
    rw [hker] at h0; exact h0
  have hP₀c : P₀.comap (algebraMap (Localization.Away g) A₀) = IS₁ := by
    ext x; rw [Ideal.mem_comap, hmem, hμa, Ideal.Quotient.eq_zero_iff_mem]
  letI : Algebra A A₀ := ((algebraMap (Localization.Away g) A₀).comp (algebraMap A (Localization.Away g))).toAlgebra
  haveI : IsScalarTower A (Localization.Away g) A₀ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hmapA : IS.map (algebraMap A A₀) = P₀ := by
    rw [IsScalarTower.algebraMap_eq A (Localization.Away g) A₀, ← Ideal.map_map]
  have hcomA : P₀.comap (algebraMap A A₀) = IS := by
    rw [IsScalarTower.algebraMap_eq A (Localization.Away g) A₀, ← Ideal.comap_comap, hP₀c, hIS₁c]
  haveI : Algebra.FinitePresentation A (Localization.Away g) := IsLocalization.Away.finitePresentation g
  haveI : Algebra.FiniteType k (Localization.Away g) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  haveI : IsNoetherianRing (Localization.Away g) := Algebra.FiniteType.isNoetherianRing k _
  haveI : IsReduced (Localization.Away g) :=
    isReduced_localizationPreserves (Submonoid.powers g) _ inferInstance
  haveI : Algebra.FiniteType k A₀ := Algebra.FiniteType.trans (S := Localization.Away g) inferInstance inferInstance
  haveI : IsNoetherianRing A₀ := Algebra.FiniteType.isNoetherianRing k A₀
  haveI : IsReduced A₀ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.isReduced_of_etale (A := Localization.Away g)
  haveI : Algebra.Etale A (Localization.Away g) := Algebra.Etale.of_isLocalizationAway g
  haveI : Algebra.Etale A A₀ := Algebra.Etale.comp A (Localization.Away g) A₀
  haveI : Algebra.FiniteType A A₀ := Algebra.FiniteType.trans (S := Localization.Away g) inferInstance inferInstance
  obtain ⟨g₂, hg₂, hk₂⟩ := _root_.Desingularization.FunctorialResolution.KaehlerRank.exists_not_mem_mul_eq_zero_of_map_eq_zero P₀
  haveI : IsDomain (Localization.Away g ⧸ IS₁) := Ideal.Quotient.isDomain IS₁
  have hμ2 : μ g₂ ≠ 0 := fun h0 => hg₂ ((hmem g₂).2 h0)
  set h := g₂ * r (μ g₂) with hh
  have hμh : μ h = μ g₂ * μ g₂ := by rw [hh, map_mul, hμr]
  have hhP : h ∉ P₀ := by rw [hmem, hμh]; exact mul_ne_zero hμ2 hμ2
  have hdisj₀ : Disjoint (Submonoid.powers h : Set A₀) P₀ := by
    rwa [Ideal.disjoint_powers_iff_notMem_of_isPrime]
  have hIS' : IS.map (algebraMap A (Localization.Away h)) = P₀.map (algebraMap A₀ (Localization.Away h)) := by
    rw [IsScalarTower.algebraMap_eq A A₀ (Localization.Away h), ← Ideal.map_map, hmapA]
  haveI : IsScalarTower k A (Localization.Away h) := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [IsScalarTower.algebraMap_apply k A₀ (Localization.Away h), IsScalarTower.algebraMap_apply A A₀ (Localization.Away h),
      IsScalarTower.algebraMap_apply k (Localization.Away g) A₀, IsScalarTower.algebraMap_apply k A (Localization.Away g)]
    rfl)
  haveI : Algebra.Etale A₀ (Localization.Away h) := Algebra.Etale.of_isLocalizationAway h
  haveI : Algebra.FinitePresentation A₀ (Localization.Away h) := IsLocalization.Away.finitePresentation h
  refine ⟨Localization.Away h, inferInstance, inferInstance, inferInstance, inferInstance,
    Algebra.Etale.comp A A₀ (Localization.Away h),
    Algebra.FiniteType.trans (S := A₀) inferInstance inferInstance,
    isReduced_localizationPreserves (Submonoid.powers h) _ inferInstance, ?_⟩
  set P' := IS.map (algebraMap A (Localization.Away h)) with hP'def
  have hP' : P' = P₀.map (algebraMap A₀ (Localization.Away h)) := hIS'
  haveI hP'p : P'.IsPrime := by
    rw [hP']; exact IsLocalization.isPrime_of_isPrime_disjoint (.powers h) _ P₀ hP₀p hdisj₀
  have hP'c : P'.comap (algebraMap A₀ (Localization.Away h)) = P₀ := by
    rw [hP']; exact IsLocalization.under_map_of_isPrime_disjoint (.powers h) _ hP₀p hdisj₀
  refine ⟨hP'p, ?_, ?_, ?_⟩
  · have h0 := congrArg (Ideal.comap (algebraMap A A₀)) hP'c
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq, hcomA] at h0
    exact h0
  · intro hreg
    haveI : IsDomain (Localization.AtPrime P₀) :=
      _root_.Desingularization.FunctorialResolution.KaehlerRank.isDomain_localization_of_unramified_flat IS P₀ hcomA hreg
    refine _root_.Desingularization.FunctorialResolution.KaehlerRank.isDomain_away_of_isDomain_localization P₀ h hhP (fun y hy => ?_)
    rw [hh, mul_comm g₂, mul_assoc, hk₂ y hy, mul_zero]
  have hrhu : IsUnit (algebraMap A₀ (Localization.Away h) (r (μ g₂))) :=
    isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit h)
  let ρ₀ : A₀ →+* Localization.Away h := (algebraMap A₀ (Localization.Away h)).comp (r.toRingHom.comp μ)
  have hρ₀u : IsUnit (ρ₀ h) := by
    show IsUnit (algebraMap A₀ (Localization.Away h) (r (μ h)))
    rw [hμh, map_mul, map_mul]; exact hrhu.mul hrhu
  let ρA : Localization.Away h →+* Localization.Away h := IsLocalization.Away.lift h hρ₀u
  have hρA : ∀ a : A₀, ρA (algebraMap A₀ _ a) = algebraMap A₀ _ (r (μ a)) := IsLocalization.Away.lift_eq _ hρ₀u
  have hρI : ∀ x ∈ P', ρA x = 0 := by
    intro x hx
    have : P' ≤ RingHom.ker ρA := by
      rw [hP', Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker, hρA, (hmem a).mp ha, map_zero, map_zero]
    exact this hx
  have hρk : ∀ c : k, ρA (algebraMap k (Localization.Away h) c) = algebraMap k (Localization.Away h) c := by
    intro c
    rw [IsScalarTower.algebraMap_apply k A₀ (Localization.Away h), hρA,
      IsScalarTower.algebraMap_apply k (Localization.Away g) A₀, hμa, Ideal.Quotient.mk_algebraMap, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply k (Localization.Away g) A₀]
  have hρ : (Ideal.Quotient.mk P').comp ρA = Ideal.Quotient.mk P' := by
    apply IsLocalization.ringHom_ext (Submonoid.powers h)
    ext a
    simp only [RingHom.comp_apply]
    rw [hρA, Ideal.Quotient.eq, ← map_sub, hP']
    apply Ideal.mem_map_of_mem
    rw [hmem, map_sub, hμr, sub_self]
  let ρ : Localization.Away h ⧸ P' →ₐ[k] Localization.Away h :=
    { Ideal.Quotient.lift P' ρA hρI with
      commutes' := fun c => by
        show Ideal.Quotient.lift P' ρA hρI (algebraMap k _ c) = _
        rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.lift_mk, hρk] }
  refine ⟨ρ, d, fun i => algebraMap A (Localization.Away h) (t i), fun x => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    show Ideal.Quotient.mk P' (Ideal.Quotient.lift P' ρA hρI (Ideal.Quotient.mk P' y)) = _
    rw [Ideal.Quotient.lift_mk]
    exact RingHom.congr_fun hρ y
  let f1 : Localization.Away g ⧸ IS₁ →+* A₀ ⧸ P₀ := Ideal.quotientMap P₀ (algebraMap _ A₀) Ideal.le_comap_map
  have hf1 : f1.Etale := by
    apply RingHom.Etale.of_bijective
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
      rw [Ideal.Quotient.eq_zero_iff_mem, ← hP₀c]; exact hz
    · intro z
      obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (μ a')
      refine ⟨Ideal.Quotient.mk IS₁ a, ?_⟩
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, hmem, map_sub, hμa, ha, sub_self]
  have hf2 := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.quotientMap_localizationAway_etale h P₀ hhP P' hP'
  have hcomp := RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.stableUnderComposition _ _ hB1 hf1) hf2
  convert hcomp using 1
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, RingHom.comp_apply]
    rw [← Ideal.Quotient.mk_algebraMap k IS₁ c, Ideal.quotientMap_mk, Ideal.quotientMap_mk,
      ← IsScalarTower.algebraMap_apply k (Localization.Away g) A₀,
      ← IsScalarTower.algebraMap_apply k A₀ (Localization.Away h), Ideal.Quotient.mk_algebraMap]
  · intro i
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, RingHom.comp_apply]
    rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, IsScalarTower.algebraMap_apply A A₀ (Localization.Away h)]
    rfl

end

end Desingularization.FunctorialResolution.GoodSetups.EtaleNeighbourhoods
