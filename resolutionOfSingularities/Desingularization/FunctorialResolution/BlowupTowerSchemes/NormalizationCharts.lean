import Desingularization.FunctorialResolution.BlowupTowerSchemes.NormalizationCharts.BasicOpens
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Desingularization.FunctorialResolution.BlowupTowerSchemes

variable {A : Type u} [CommRing A]

instance quasiCompact_fractionField_point [IsNoetherianRing A] {B : Scheme.{u}} (ηB : Spec (CommRingCat.of (FractionRing A)) ⟶ B) :
    QuasiCompact ηB := by
  have : IsNoetherianRing (FractionRing A) :=
    IsLocalization.isNoetherianRing (nonZeroDivisors A) _ inferInstance
  infer_instance

instance quasiSeparated_fractionField_point [IsNoetherianRing A] {B : Scheme.{u}} (ηB : Spec (CommRingCat.of (FractionRing A)) ⟶ B) :
    QuasiSeparated ηB := by
  have h : QuasiSeparated (terminal.from (Spec (CommRingCat.of (FractionRing A)))) :=
    (quasiSeparatedSpace_iff_quasiSeparated _).mp inferInstance
  rw [← terminalIsTerminal.hom_ext (ηB ≫ terminal.from B) (terminal.from _)] at h
  exact QuasiSeparated.of_comp ηB (terminal.from B)

namespace NormalizationCharts

noncomputable def integralClosureEquiv {B : Scheme.{u}} (f : Spec (CommRingCat.of (FractionRing A)) ⟶ B) (V : B.Opens)
    (h : f ⁻¹ᵁ V = ⊤) (T : Subalgebra A (FractionRing A)) (hinj : Function.Injective (genericSection f V h))
    (hrange : ∀ x, x ∈ T ↔ ∃ y, genericSection f V h y = x) :
    letI := (f.app V).hom.toAlgebra
    integralClosure Γ(B, V) Γ(Spec (CommRingCat.of (FractionRing A)), f ⁻¹ᵁ V) ≃+*
      integralClosure T (FractionRing A) :=
  letI := (f.app V).hom.toAlgebra
  { toFun := fun y => ⟨fractionFieldSectionsEquiv (f ⁻¹ᵁ V) h y, (isIntegral_iff f V h T hinj hrange y).mp y.2⟩
    invFun := fun x => ⟨(fractionFieldSectionsEquiv (f ⁻¹ᵁ V) h).symm x, (isIntegral_iff f V h T hinj hrange _).mpr
      (by rw [RingEquiv.apply_symm_apply]; exact x.2)⟩
    left_inv := fun y => Subtype.ext ((fractionFieldSectionsEquiv (f ⁻¹ᵁ V) h).symm_apply_apply y)
    right_inv := fun x => Subtype.ext ((fractionFieldSectionsEquiv (f ⁻¹ᵁ V) h).apply_symm_apply x)
    map_mul' := fun x y => Subtype.ext (map_mul (fractionFieldSectionsEquiv (f ⁻¹ᵁ V) h) _ _)
    map_add' := fun x y => Subtype.ext (map_add (fractionFieldSectionsEquiv (f ⁻¹ᵁ V) h) _ _) }

theorem finite_integralClosure_chart (k : Type u) [Field k] [PerfectField k] [IsReduced A] [Algebra k A] [Algebra.FiniteType k A]
    {B : Scheme.{u}} (f : Spec (CommRingCat.of (FractionRing A)) ⟶ B) (V : B.Opens)
    (h : f ⁻¹ᵁ V = ⊤) (T : Subalgebra A (FractionRing A)) (hinj : Function.Injective (genericSection f V h))
    (hrange : ∀ x, x ∈ T ↔ ∃ y, genericSection f V h y = x) (hfg : T.FG) :
    letI := (f.app V).hom.toAlgebra
    Module.Finite Γ(B, V) (integralClosure Γ(B, V) Γ(Spec (CommRingCat.of (FractionRing A)), f ⁻¹ᵁ V)) := by
  letI := (f.app V).hom.toAlgebra
  haveI := finite_integralClosure k T hfg
  refine Module.Finite.of_equiv_equiv (sectionsEquiv f V h T hinj hrange).symm
    (integralClosureEquiv f V h T hinj hrange).symm (RingHom.ext fun x => ?_)
  apply (integralClosureEquiv f V h T hinj hrange).injective
  apply Subtype.ext
  simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, RingEquiv.apply_symm_apply]
  change fractionFieldSectionsEquiv (f ⁻¹ᵁ V) h (f.app V _) = _
  rw [← genericSection_eq, ← sectionsEquiv_apply f V h T hinj hrange, RingEquiv.apply_symm_apply]
  rfl

end NormalizationCharts

private lemma isLocallyNormal_of_ringEquiv_aux {R C : Type u} [CommRing R] [CommRing C] (e : R ≃+* C)
    (hC : Desingularization.FunctorialResolution.AffineCharts.IsLocallyNormal C) :
    Desingularization.FunctorialResolution.AffineCharts.IsLocallyNormal R := by
  intro p hp
  let q : Ideal C := p.comap (e.symm : C →+* R)
  haveI : q.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨h1, h2⟩ := hC q
  have hmap : Submonoid.map e.symm.toMonoidHom q.primeCompl = p.primeCompl := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨e x, ?_, by simp⟩
      change (e.symm (e x)) ∉ p
      simpa using hx
  let φ : Localization.AtPrime q ≃+* Localization.AtPrime p :=
    IsLocalization.ringEquivOfRingEquiv (M := q.primeCompl) (T := p.primeCompl) _ _ e.symm hmap
  exact ⟨MulEquiv.isDomain _ φ.symm.toMulEquiv, IsIntegrallyClosed.of_equiv φ⟩

private lemma stalk_normal_of_isAffineOpen_aux {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (hL : Desingularization.FunctorialResolution.AffineCharts.IsLocallyNormal Γ(X, U)) (x : X) (hx : x ∈ U) :
    IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) := by
  let := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  haveI := hU.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨h1, h2⟩ := hL (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  let φ : X.presheaf.stalk x ≃+* Localization.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    (IsLocalization.algEquiv (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (X.presheaf.stalk (⟨x, hx⟩ : U)) (Localization.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal)).toRingEquiv
  exact ⟨MulEquiv.isDomain _ φ.toMulEquiv, IsIntegrallyClosed.of_equiv φ.symm⟩

set_option backward.isDefEq.respectTransparency.types false in
private lemma isFinite_of_iSup_aux {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u} (V : ι → Y.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = ⊤) (hA : ∀ i, IsAffineOpen (f ⁻¹ᵁ V i))
    (hF : ∀ i, (f.app (V i)).hom.Finite) : IsFinite f := by
  rw [HasAffineProperty.iff_of_iSup_eq_top (P := @IsFinite)
    (Q := fun X _ f _ ↦ IsAffine X ∧ RingHom.Finite (f.appTop).hom)
    (fun i => (⟨V i, hV i⟩ : Y.affineOpens)) (by exact hcov)]
  intro i
  refine ⟨hA i, ?_⟩
  simp only [morphismRestrict_appTop]
  refine (RingHom.finite_respectsIso.cancel_right_isIso _ _).mpr ?_
  have he : (V i).ι ''ᵁ ⊤ = V i := Scheme.Opens.ι_image_top _
  rw [he]
  exact hF i

open NormalizationCharts in
theorem normalization_charts (k : Type u) [Field k] [PerfectField k] [IsReduced A] [Algebra k A] [Algebra.FiniteType k A]
    {B : Scheme.{u}} (ηB : Spec (CommRingCat.of (FractionRing A)) ⟶ B) {κ : Type u} (V : κ → B.Opens)
    (hV : ∀ c, IsAffineOpen (V c)) (hcov : ⨆ c, V c = ⊤) (hpre : ∀ c, ηB ⁻¹ᵁ V c = ⊤)
    (T : κ → Subalgebra A (FractionRing A)) (hinj : ∀ c, Function.Injective (genericSection ηB (V c) (hpre c)))
    (hrange : ∀ c x, x ∈ T c ↔ ∃ y, genericSection ηB (V c) (hpre c) y = x) (hfg : ∀ c, (T c).FG) :
    haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
    Desingularization.FunctorialResolution.Ingredients.IsNormalization ηB.fromNormalization ∧
      (∀ c, IsAffineOpen (ηB.fromNormalization ⁻¹ᵁ V c)) ∧
      ∀ c (h : ηB.toNormalization ⁻¹ᵁ (ηB.fromNormalization ⁻¹ᵁ V c) = ⊤),
        Function.Injective (genericSection ηB.toNormalization _ h) ∧
        ∀ x, x ∈ (integralClosure (T c) (FractionRing A)).restrictScalars A ↔
          ∃ y, genericSection ηB.toNormalization _ h y = x := by
  haveI hA : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hpre' : ∀ c, ηB.toNormalization ⁻¹ᵁ (ηB.fromNormalization ⁻¹ᵁ V c) = ⊤ := fun c => by
    rw [← Scheme.Hom.comp_preimage, Scheme.Hom.toNormalization_fromNormalization]
    exact hpre c
  have hchart := fun c =>
    normalization_chart ηB (V c) (hV c) (hpre c) (T c) (hinj c) (hrange c) (hpre' c)
  have hAff : ∀ c, IsAffineOpen (ηB.fromNormalization ⁻¹ᵁ V c) := fun c => (hV c).preimage _
  refine ⟨?_, hAff, fun c h => normalization_chart ηB (V c) (hV c) (hpre c) (T c) (hinj c) (hrange c) h⟩
  have hfinapp : ∀ c, (ηB.fromNormalization.app (V c)).hom.Finite := fun c => by
    rw [Scheme.Hom.fromNormalization_app _ (hV c), CommRingCat.hom_comp,
      RingHom.finite_respectsIso.cancel_right_isIso, CommRingCat.hom_ofHom]
    exact RingHom.finite_algebraMap.mpr
      (finite_integralClosure_chart k ηB (V c) (hpre c) (T c) (hinj c) (hrange c) (hfg c))
  have hfin : IsFinite ηB.fromNormalization := isFinite_of_iSup_aux _ V hV hcov hAff hfinapp
  have hnorm : Desingularization.FunctorialResolution.Ingredients.IsNormalScheme ηB.normalization := by
    intro x
    have hx : ηB.fromNormalization.base x ∈ (⨆ c, V c) := by rw [hcov]; trivial
    obtain ⟨c, hc⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    refine stalk_normal_of_isAffineOpen_aux (hAff c) ?_ x hc
    exact isLocallyNormal_of_ringEquiv_aux
      ((ηB.normalizationObjIso (hV c)).commRingCatIsoToRingEquiv.trans
        (integralClosureEquiv ηB (V c) (hpre c) (T c) (hinj c) (hrange c)))
      (locallyNormal_integralClosure k (T c) (hfg c))
  have hcond : ∀ c, ∃ t : Γ(B, V c), IsUnit (genericSection ηB (V c) (hpre c) t) ∧
      ∀ x : FractionRing A, IsIntegral (T c) x → ∃ a ∈ T c, a = genericSection ηB (V c) (hpre c) t * x := by
    intro c
    obtain ⟨t, ht, htx⟩ := exists_conductor_element k (T c) (hfg c)
    obtain ⟨y, hy⟩ := (hrange c t).mp t.2
    haveI := isFractionRing_subalgebra (T c)
    refine ⟨y, ?_, fun x hx => ?_⟩
    · rw [hy]
      exact IsLocalization.map_units (FractionRing A) (⟨t, ht⟩ : nonZeroDivisors (T c))
    · obtain ⟨a, ha⟩ := htx x hx
      exact ⟨a, a.2, by rw [hy, ha]⟩
  choose t ht htc using hcond
  have hBred : ∀ c, IsReduced Γ(B, V c) := fun c => isReduced_of_injective _ (hinj c)
  have hBnzd : ∀ c, t c ∈ nonZeroDivisors Γ(B, V c) := fun c =>
    mem_nonZeroDivisors_of_isUnit_map _ (hinj c) (ht c)
  refine ⟨hfin, hnorm, ⨆ c, B.basicOpen (t c), dense_iSup_basicOpen V hV hcov t hBnzd hBred, ?_, ?_⟩
  · have hiso : ∀ c, IsIso (ηB.fromNormalization ∣_ B.basicOpen (t c)) := fun c =>
      isIso_over_basicOpen ηB (V c) (hV c) (hpre c) (T c) (hinj c) (hrange c) (t c) (ht c) (htc c)
    refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
      (fun c => (⨆ c, B.basicOpen (t c)).ι ⁻¹ᵁ B.basicOpen (t c)) ?_).mpr fun c => ?_
    · rw [← Scheme.Hom.preimage_iSup]
      exact Scheme.Opens.ι_preimage_self _
    · rw [(MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff (morphismRestrictRestrict _ _ _)]
      have hle : (⨆ c, B.basicOpen (t c)).ι ''ᵁ (⨆ c, B.basicOpen (t c)).ι ⁻¹ᵁ B.basicOpen (t c) =
          B.basicOpen (t c) := by
        rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
        exact inf_eq_right.mpr (le_iSup (fun c => B.basicOpen (t c)) c)
      rw [(MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff (morphismRestrictEq _ hle)]
      exact hiso c
  · have hpb : ηB.fromNormalization ⁻¹ᵁ (⨆ c, B.basicOpen (t c)) =
        ⨆ c, ηB.normalization.basicOpen (ηB.fromNormalization.app (V c) (t c)) := by
      rw [Scheme.Hom.preimage_iSup]
      simp only [Scheme.preimage_basicOpen]
    rw [hpb]
    refine dense_iSup_basicOpen (fun c => ηB.fromNormalization ⁻¹ᵁ V c) hAff ?_ _ ?_ ?_
    · rw [← Scheme.Hom.preimage_iSup, hcov]
      simp
    · intro c
      have hgen : genericSection ηB.toNormalization _ (hpre' c) (ηB.fromNormalization.app (V c) (t c)) =
          genericSection ηB (V c) (hpre c) (t c) := by
        rw [Scheme.Hom.app_eq_appLE]
        exact genericSection_comp ηB.fromNormalization ηB ηB.toNormalization
          (Scheme.Hom.toNormalization_fromNormalization ηB) (V c) _ le_rfl (hpre c) (hpre' c) (t c)
      exact mem_nonZeroDivisors_of_isUnit_map _ (hchart c).1 (hgen ▸ ht c)
    · intro c
      exact isReduced_of_injective _ (hchart c).1

end Desingularization.FunctorialResolution.BlowupTowerSchemes
