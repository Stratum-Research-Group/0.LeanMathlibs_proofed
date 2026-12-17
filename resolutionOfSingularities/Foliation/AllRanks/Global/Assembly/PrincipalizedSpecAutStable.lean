import Foliation.AllRanks.Global.Assembly.PrincipalizedSpecDerivationStable
import Foliation.Curves.GaloisCharts.ResolutionAutomorphismStability

open AlgebraicGeometry CategoryTheory Limits Foliation.Statement CompleteModels Desingularization.SemistableReduction.SchemeModels Foliation.Compat.Regularity

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

theorem isUnit_of_ringEquiv_apply_eq_mul {D : Type*} [CommRing D] [IsDomain D] [IsNoetherianRing D] (σ : D ≃+* D) (f u : D)
    (hf : f ≠ 0) (hu : σ f = u * f) : IsUnit u := by
  let J : Ideal D := Ideal.span {f}
  have hJ : ∀ x ∈ J, σ x ∈ J := by
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [map_mul, hu]
    exact Ideal.mem_span_singleton'.2 ⟨σ c * u, by ring⟩
  have hit : ∀ n (x : D), x ∈ J.comap ((σ : D →+* D) ^ n) → x ∈ J.comap ((σ : D →+* D) ^ (n + 1)) := by
    intro n x hx
    simp only [Ideal.mem_comap, RingHom.coe_pow] at hx ⊢
    rw [Function.iterate_succ_apply']
    exact hJ _ hx
  let c : ℕ →o Ideal D := ⟨fun n => J.comap ((σ : D →+* D) ^ n), monotone_nat_of_le_succ (fun n x hx => hit n x hx)⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance c
  have hinv : Function.LeftInverse (σ : D → D) (σ.symm : D → D) := fun x => σ.apply_symm_apply x
  have h1 : (σ.symm : D → D)^[n + 1] f ∈ c (n + 1) := by
    show (σ.symm : D → D)^[n + 1] f ∈ J.comap ((σ : D →+* D) ^ (n + 1))
    simp only [Ideal.mem_comap, RingHom.coe_pow]
    rw [show ((σ : D →+* D) : D → D) = (σ : D → D) from rfl, (hinv.iterate (n + 1)) f]
    exact Ideal.subset_span rfl
  rw [← hn (n + 1) (Nat.le_succ n)] at h1
  have h2 : σ.symm f ∈ J := by
    have e : ((σ : D →+* D) ^ n) ((σ.symm : D → D)^[n + 1] f) = σ.symm f := by
      rw [RingHom.coe_pow, Function.iterate_succ_apply]
      exact (hinv.iterate n) (σ.symm f)
    have h1' : ((σ : D →+* D) ^ n) ((σ.symm : D → D)^[n + 1] f) ∈ J := h1
    rwa [e] at h1'
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 h2
  have h3 : f = σ d * u * f := by
    have := congrArg σ hd
    rw [σ.apply_symm_apply, map_mul, hu] at this
    linear_combination (-1 : D) * this
  have h4 : (σ d * u - 1) * f = 0 := by rw [sub_mul, ← h3]; ring
  have h5 : σ d * u = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right hf)
  exact IsUnit.of_mul_eq_one (σ d) (by rw [mul_comm]; exact h5)

section
variable (k : Type u) [Field k] {E : Type u} [Field E] [Algebra k E] (D : Subalgebra k E) (f : D)

theorem principalIdealSheaf_comap_specAut (σ : E ≃ₐ[k] E) (hσ : D.map σ.toAlgHom = D) (u : D) (hu : σ (f : E) = u * f)
    (hunit : IsUnit u) : (principalIdealSheaf k D f).comap (Curves.GaloisCharts.specRestrictAlgEquiv D σ hσ) = principalIdealSheaf k D f := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  have h1 := Scheme.IdealSheafData.comap_ideal_eq_map_appLE (principalIdealSheaf k D f) (Curves.GaloisCharts.specRestrictAlgEquiv D σ hσ)
    ⟨⊤, isAffineOpen_top _⟩ ⟨(Curves.GaloisCharts.specRestrictAlgEquiv D σ hσ) ⁻¹ᵁ ⊤, isAffineOpen_top _⟩ le_rfl
  rw [Scheme.Hom.appLE_eq_app] at h1
  refine h1.trans ?_
  rw [principalIdealSheaf, Scheme.IdealSheafData.ofIdealTop_ideal_top, Ideal.map_span, Set.image_singleton]
  have e1 : ((Curves.GaloisCharts.specRestrictAlgEquiv D σ hσ).app ⊤).hom ((Scheme.ΓSpecIso (.of D)).inv f) =
      (Scheme.ΓSpecIso (.of D)).inv (Curves.GaloisCharts.restrictAlgEquivOfMapEq D σ hσ f) :=
    Curves.GaloisCharts.specRestrictAlgEquiv_appTop D σ hσ f
  have e2 : Curves.GaloisCharts.restrictAlgEquivOfMapEq D σ hσ f = u * f := Subtype.ext hu
  rw [e1, e2, map_mul]
  exact Ideal.span_singleton_mul_left_unit (hunit.map _) _

end

section
variable (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (P : PrincipalizationRule.{u})
  (k : Type u) [Field k] [CharZero k] {E : Type u} [Field E] [Algebra k E] (D : Subalgebra k E) (hD : D.FG) (f : D)
  (hf : f ≠ 0) [AlgebraicGeometry.IsIntegral (specResolutionSeq R k D hD).top] (hP : IsGoodPrincipalizationRule P)
  [AlgebraicGeometry.IsIntegral (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top]
include hR hf hP

theorem exists_principalizationOfResolvedSpec_iso_lift (hSm : Hironaka.IsSmoothOfRelDimFunctorial R) (σ : E ≃ₐ[k] E) (hσ : D.map σ.toAlgHom = D)
    (hu : ∃ u ∈ D, σ (f : E) = u * f) :
    ∃ τ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ≅ (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top,
      τ.hom ≫ principalizedSpecToSpec R hR P k D hD f hf = principalizedSpecToSpec R hR P k D hD f hf ≫ Curves.GaloisCharts.specRestrictAlgEquiv D σ hσ := by
  obtain ⟨τ1, hτ1⟩ := Curves.GaloisCharts.exists_resolutionTop_lift_of_algEquiv R k D hD hSm σ hσ
  obtain ⟨u, huD, hfu⟩ := hu
  haveI : Algebra.FiniteType k D := (Subalgebra.fg_iff_finiteType D).1 hD
  haveI : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing k D
  have hunit : IsUnit (⟨u, huD⟩ : D) :=
    isUnit_of_ringEquiv_apply_eq_mul (Curves.GaloisCharts.restrictAlgEquivOfMapEq D σ hσ) f ⟨u, huD⟩ hf (Subtype.ext hfu)
  have hIeq : ((principalIdealSheaf k D f).comap (specResolutionSeq R k D hD).topMap).comap τ1.hom = (principalIdealSheaf k D f).comap (specResolutionSeq R k D hD).topMap := by
    rw [← Scheme.IdealSheafData.comap_comp, hτ1, Scheme.IdealSheafData.comap_comp,
      principalIdealSheaf_comap_specAut k D f σ hσ ⟨u, huD⟩ hfu hunit]
  haveI := Curves.GaloisCharts.locallyOfFiniteType_specStructureMap k D hD
  haveI := specResolutionSeq_smooth R hR k D hD
  haveI := specResolutionSeq_isProper R hR k D hD
  have hp : τ1.hom ≫ ((specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D) = (specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D := by
    rw [← Category.assoc, hτ1, Category.assoc, Curves.GaloisCharts.specRestrictAlgEquiv_comp_specStructureMap]
  have hI' : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (((principalIdealSheaf k D f).comap (specResolutionSeq R k D hD).topMap).comap τ1.hom) :=
    by rw [hIeq]; exact specResolutionSeq_principalIdealSheaf_isEffectiveCartier R hR k D hD f hf
  have hpb := hP.pullback_etale k (specResolutionSeq R k D hD).top (specResolutionSeq R k D hD).top ((specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D)
    ((specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D) τ1.hom hp _ (specResolutionSeq_principalIdealSheaf_isEffectiveCartier R hR k D hD f hf) hI'
  have key : ∀ (J : (specResolutionSeq R k D hD).top.IdealSheafData) (hJ : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor J),
      J = (principalIdealSheaf k D f).comap (specResolutionSeq R k D hD).topMap →
      IsPullbackOutput τ1.hom (P k (specResolutionSeq R k D hD).top ((specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D) J hJ)
        (P k (specResolutionSeq R k D hD).top ((specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D) _ (specResolutionSeq_principalIdealSheaf_isEffectiveCartier R hR k D hD f hf)) →
      IsPullbackOutput τ1.hom (principalizationOfResolvedSpec R hR P k D hD f hf) (principalizationOfResolvedSpec R hR P k D hD f hf) := by
    rintro J hJ rfl h
    exact h
  obtain ⟨r, e, hr, -, -, -, hfst, -, -, -⟩ := key _ hI' hIeq hpb
  obtain ⟨τ2, hτ2⟩ := Curves.GaloisCharts.blowupSeq_exists_topIso_of_pullbackIso (principalizationOfResolvedSpec R hR P k D hD f hf).seq τ1.hom _ hr (e _ le_rfl) (hfst _ le_rfl)
  refine ⟨τ2, ?_⟩
  show τ2.hom ≫ (principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap ≫ (specResolutionSeq R k D hD).topMap =
    ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap ≫ (specResolutionSeq R k D hD).topMap) ≫ Curves.GaloisCharts.specRestrictAlgEquiv D σ hσ
  rw [← Category.assoc, hτ2, Category.assoc, hτ1, Category.assoc]

theorem principalizationOfResolvedSpec_iso_genericPoint (τ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ≅ (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top) :
    τ.hom (genericPoint (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top) = genericPoint (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top :=
  Curves.GaloisCharts.map_genericPoint_of_isIso_restrict τ.hom ⊤ ⟨genericPoint _, trivial⟩ inferInstance

theorem principalizedSpecFunctionFieldEmbedding_comp_functionFieldMapOfGenericPoint (σ : E ≃ₐ[k] E) (hσ : D.map σ.toAlgHom = D)
    (τ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ≅ (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top)
    (hτ : τ.hom ≫ principalizedSpecToSpec R hR P k D hD f hf = principalizedSpecToSpec R hR P k D hD f hf ≫ Curves.GaloisCharts.specRestrictAlgEquiv D σ hσ) :
    (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP).comp (Curves.GaloisCharts.functionFieldMapOfGenericPoint τ.hom (principalizationOfResolvedSpec_iso_genericPoint R hR P k D hD f hf hP τ)).hom =
      (σ : E →+* E).comp (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP) := by
  haveI : Nonempty (⊤ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI : Nonempty (τ.hom ⁻¹ᵁ (⊤ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens)) := ⟨⟨genericPoint _, trivial⟩⟩
  have h := principalizedSpecFunctionFieldEmbedding_unique R hR P k D hD f hf hP
    ((σ.symm : E →+* E).comp ((principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP).comp
      (Curves.GaloisCharts.functionFieldMapOfGenericPoint τ.hom (principalizationOfResolvedSpec_iso_genericPoint R hR P k D hD f hf hP τ)).hom)) ?_
  · ext x
    have := congrArg (fun g => σ (g x)) h
    simpa using this
  · intro d
    simp only [RingHom.comp_apply]
    rw [Curves.GaloisCharts.functionFieldMapOfGenericPoint_germ τ.hom (principalizationOfResolvedSpec_iso_genericPoint R hR P k D hD f hf hP τ) ⊤]
    have h1 : τ.hom.app ⊤ ((principalizedSpecToSpec R hR P k D hD f hf).appTop ((Scheme.ΓSpecIso (.of D)).inv d)) =
        (principalizedSpecToSpec R hR P k D hD f hf).appTop ((Scheme.ΓSpecIso (.of D)).inv (Curves.GaloisCharts.restrictAlgEquivOfMapEq D σ hσ d)) := by
      have := congrArg (fun g => g.appTop.hom ((Scheme.ΓSpecIso (.of D)).inv d)) hτ
      simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at this
      rw [Curves.GaloisCharts.specRestrictAlgEquiv_appTop] at this
      exact this
    change (σ.symm : E →+* E) (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.germToFunctionField ⊤
      (τ.hom.app ⊤ ((principalizedSpecToSpec R hR P k D hD f hf).appTop ((Scheme.ΓSpecIso (.of D)).inv d))))) = d
    rw [h1, principalizedSpecFunctionFieldEmbedding_germ]
    simp

theorem image_stalkImage_principalizationOfResolvedSpec_iso (σ : E ≃ₐ[k] E) (hσ : D.map σ.toAlgHom = D)
    (τ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ≅ (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top)
    (hτ : τ.hom ≫ principalizedSpecToSpec R hR P k D hD f hf = principalizedSpecToSpec R hR P k D hD f hf ≫ Curves.GaloisCharts.specRestrictAlgEquiv D σ hσ)
    (y : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top) :
    σ '' (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP '' Curves.GaloisCharts.stalkImage (τ.hom y)) = principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP '' Curves.GaloisCharts.stalkImage y := by
  show σ '' (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP '' Set.range (stalkToFunctionField (τ.hom y)).hom) =
    principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP '' Set.range (stalkToFunctionField y).hom
  have hsurj : Function.Surjective (τ.hom.stalkMap y).hom :=
    ((ConcreteCategory.isIso_iff_bijective (τ.hom.stalkMap y)).mp inferInstance).2
  have hE := principalizedSpecFunctionFieldEmbedding_comp_functionFieldMapOfGenericPoint R hR P k D hD f hf hP σ hσ τ hτ
  have hT := Curves.GaloisCharts.stalkToFunctionField_comp_functionFieldMapOfGenericPoint_eq_stalkMap τ.hom (principalizationOfResolvedSpec_iso_genericPoint R hR P k D hD f hf hP τ) y
  have key : ∀ a, σ (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP ((stalkToFunctionField (τ.hom y)).hom a)) =
      principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP ((stalkToFunctionField y).hom ((τ.hom.stalkMap y).hom a)) := by
    intro a
    have h2 := congrArg (fun g => (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP) (g.hom a)) hT
    have h3 := congrArg (fun g => g ((stalkToFunctionField (τ.hom y)).hom a)) hE
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2 h3
    rw [← h2, h3]
    rfl
  ext z
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨w, ⟨b, ⟨a, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, (key a).symm⟩
  · rintro ⟨b, ⟨c, rfl⟩, rfl⟩
    obtain ⟨a, rfl⟩ := hsurj c
    exact ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, key a⟩

theorem map_mem_principalizedResolutionLocalRings_of_algEquiv (hSm : Hironaka.IsSmoothOfRelDimFunctorial R) (σ : E ≃ₐ[k] E) (hσ : D.map σ.toAlgHom = D)
    (hu : ∃ u ∈ D, σ (f : E) = u * f) (O : Subalgebra k E) (hO : O ∈ principalizedResolutionLocalRings R P k D hD f) :
    O.map σ.toAlgHom ∈ principalizedResolutionLocalRings R P k D hD f := by
  obtain ⟨τ, hτ⟩ := exists_principalizationOfResolvedSpec_iso_lift R hR P k D hD f hf hP hSm σ hσ hu
  obtain ⟨y, hy⟩ := (mem_principalizedResolutionLocalRings_iff_stalkImage R hR P k D hD f hf hP O).1 hO
  refine (mem_principalizedResolutionLocalRings_iff_stalkImage R hR P k D hD f hf hP _).2 ⟨τ.inv y, ?_⟩
  rw [Subalgebra.coe_map, hy, ← image_stalkImage_principalizationOfResolvedSpec_iso R hR P k D hD f hf hP σ hσ τ hτ (τ.inv y)]
  simp

end

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

open Assembly

theorem resolvedLocalRingsAutStable : ResolvedLocalRingsAutStable.{u} := by
  intro R hR P hP k E _ _ _ _ _ K _ D hD _ _ f hf _ σ hσ hu O hO
  haveI := specResolutionSeq_isIntegral R hR.1 k D hD
  haveI := principalizationOfResolvedSpec_isIntegral R hR.1 P k D hD f hf hP
  exact map_mem_principalizedResolutionLocalRings_of_algEquiv R hR.1 P k D hD f hf hP hR.2.1 σ hσ hu O hO

theorem principalizedResolutionProperties_of_smoothStableCover (h7 : ResolvedLocalRingsSmoothStableCover.{u}) : PrincipalizedResolutionProperties.{u} := principalizedResolutionProperties_of_autStable_smoothStableCover resolvedLocalRingsAutStable h7

end Foliation.AllRanks.Global.Assembly
