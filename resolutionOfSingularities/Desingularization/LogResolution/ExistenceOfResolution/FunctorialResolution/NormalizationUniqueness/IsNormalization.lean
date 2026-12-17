import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.NormalityFromStalks
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpen
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.IsNormalization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.IsNormalization {X N : Scheme.{u}} (ν : N ⟶ X) : Prop :=
  IsFinite ν ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme N ∧
    ∃ U : X.Opens, Dense (U : Set X) ∧ IsIso (ν ∣_ U) ∧ Dense ((ν ⁻¹ᵁ U : N.Opens) : Set N)

set_option backward.isDefEq.respectTransparency false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isIso_of_integralClosure_sections {X M N : Scheme.{u}} (q : M ⟶ X) (ν : N ⟶ X) [IsAffineHom ν] (φ : M ⟶ N)
    [IsAffineHom φ] (hφ : φ ≫ ν = q)
    (hM : ∀ V : X.affineOpens, letI := (q.app V.1).hom.toAlgebra
      Nonempty (Γ(M, q ⁻¹ᵁ V.1) ≃ₐ[Γ(X, V.1)] integralClosure Γ(X, V.1) (FractionRing Γ(X, V.1))))
    (hN : ∀ V : X.affineOpens, letI := (ν.app V.1).hom.toAlgebra
      Nonempty (Γ(N, ν ⁻¹ᵁ V.1) ≃ₐ[Γ(X, V.1)] integralClosure Γ(X, V.1) (FractionRing Γ(X, V.1)))) :
    IsIso φ := by
  subst hφ
  have core : ∀ V : X.affineOpens, IsIso (φ.app (ν ⁻¹ᵁ V.1)) := by
    intro V
    obtain ⟨eB⟩ := hN V
    obtain ⟨eC⟩ := hM V
    letI := (ν.app V.1).hom.toAlgebra
    letI := ((φ ≫ ν).app V.1).hom.toAlgebra
    let g : Γ(N, ν ⁻¹ᵁ V.1) →ₐ[Γ(X, V.1)] Γ(M, (φ ≫ ν) ⁻¹ᵁ V.1) :=
      { (φ.app (ν ⁻¹ᵁ V.1)).hom with
        commutes' := fun a => by
          rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, Scheme.Hom.comp_app]
          rfl }
    have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.bijective_of_integralClosure_equiv eB eC g
    exact (ConcreteCategory.isIso_iff_bijective _).mpr hb
  have hcov : ⨆ V : X.affineOpens, ν ⁻¹ᵁ V.1 = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    obtain ⟨V, hV, hyV, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
      (show ν y ∈ (⊤ : X.Opens) from trivial)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hyV⟩
  rw [← MorphismProperty.isomorphisms.iff,
    IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme) _ hcov]
  intro V
  haveI : IsAffine (φ ⁻¹ᵁ (ν ⁻¹ᵁ V.1)) := (V.2.preimage ν).preimage φ
  haveI : IsAffine (ν ⁻¹ᵁ V.1) := V.2.preimage ν
  have key : ∀ W' : N.Opens, W' = ν ⁻¹ᵁ V.1 → IsIso (φ.app W') := by
    rintro _ rfl; exact core V
  haveI : IsIso (φ ∣_ (ν ⁻¹ᵁ V.1)).appTop := by
    rw [morphismRestrict_appTop]
    have h1 : IsIso (φ.app ((ν ⁻¹ᵁ V.1).ι ''ᵁ ⊤)) := key _ (Scheme.Opens.ι_image_top _)
    refine IsIso.comp_isIso' h1 ?_
    exact Functor.map_isIso _ _
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (arrowIsoSpecΓOfIsAffine (φ ∣_ (ν ⁻¹ᵁ V.1)))).mpr
    (inferInstanceAs (IsIso (Spec.map (φ ∣_ (ν ⁻¹ᵁ V.1)).appTop)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isNormalization_comp_iso {X X' N : Scheme.{u}} {ν : N ⟶ X} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.IsNormalization ν) (e : X ≅ X') : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.IsNormalization (ν ≫ e.hom) := by
  obtain ⟨hf, hn, U, hUd, hUi, hUp⟩ := h
  have hx : ∀ x, e.inv (e.hom x) = x := fun x => by rw [← Scheme.Hom.comp_apply, e.hom_inv_id]; rfl
  refine ⟨inferInstance, hn, e.inv ⁻¹ᵁ U, hUd.preimage e.inv.isOpenEmbedding.isOpenMap, ?_, ?_⟩
  · have hV : e.hom ⁻¹ᵁ (e.inv ⁻¹ᵁ U) = U := by
      ext x; exact show e.inv (e.hom x) ∈ U ↔ x ∈ U by rw [hx]
    have : IsIso (ν ∣_ (e.hom ⁻¹ᵁ (e.inv ⁻¹ᵁ U))) := by rw [hV]; exact hUi
    rw [morphismRestrict_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ this inferInstance
  · have hS : (((ν ≫ e.hom) ⁻¹ᵁ (e.inv ⁻¹ᵁ U) : N.Opens) : Set N) = ((ν ⁻¹ᵁ U : N.Opens) : Set N) := by
      ext x; exact show e.inv ((ν ≫ e.hom) x) ∈ U ↔ ν x ∈ U by rw [Scheme.Hom.comp_apply, hx]
    rw [hS]; exact hUp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.normalization_unique (X N₁ N₂ : Scheme.{u}) [IsLocallyNoetherian X] [IsReduced X] (ν₁ : N₁ ⟶ X) (ν₂ : N₂ ⟶ X)
    (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.IsNormalization ν₁) (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.IsNormalization ν₂) : ∃ e : N₁ ≅ N₂, e.hom ≫ ν₂ = ν₁ := by
  obtain ⟨hf₁, hn₁, U₁, hd₁, hi₁, hp₁⟩ := h₁
  obtain ⟨hf₂, hn₂, U₂, hd₂, hi₂, hp₂⟩ := h₂
  let U : X.Opens := U₁ ⊓ U₂
  have hUd : Dense (U : Set X) := hd₁.inter_of_isOpen_left hd₂ U₁.isOpen
  haveI : IsIso (ν₁ ∣_ U) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isIso_restrict_of_le ν₁ U₁ inf_le_left
  haveI : IsIso (ν₂ ∣_ U) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isIso_restrict_of_le ν₂ U₂ inf_le_right
  have hUn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme U := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isNormal_opens_of_stalks U (fun x hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.normal_stalk_of_isIso_restrict ν₁ U hn₁ hx)
  have hUpre : Dense ((U.ι ⁻¹ᵁ U : U.toScheme.Opens) : Set U) := by simp
  have hg₁ : U.ι = (inv (ν₁ ∣_ U) ≫ (ν₁ ⁻¹ᵁ U).ι) ≫ ν₁ := by
    rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  have hg₂ : U.ι = (inv (ν₂ ∣_ U) ≫ (ν₂ ⁻¹ᵁ U).ι) ≫ ν₂ := by
    rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  let φ₁ := U.ι.normalizationDesc _ ν₁ hg₁
  let φ₂ := U.ι.normalizationDesc _ ν₂ hg₂
  have hM : ∀ V : X.affineOpens, letI := (U.ι.fromNormalization.app V.1).hom.toAlgebra
      Nonempty (Γ(U.ι.normalization, U.ι.fromNormalization ⁻¹ᵁ V.1) ≃ₐ[Γ(X, V.1)]
        integralClosure Γ(X, V.1) (FractionRing Γ(X, V.1))) :=
    fun V => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.normalization_sections_integralClosure U.ι hUn U hUd hUpre V _ rfl
  haveI : IsIso φ₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isIso_of_integralClosure_sections U.ι.fromNormalization ν₁ φ₁ (U.ι.normalizationDesc_comp _ _ hg₁) hM
    (fun V => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.finite_normal_sections_integralClosure ν₁ hn₁ U₁ hd₁ hp₁ V)
  haveI : IsIso φ₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isIso_of_integralClosure_sections U.ι.fromNormalization ν₂ φ₂ (U.ι.normalizationDesc_comp _ _ hg₂) hM
    (fun V => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.finite_normal_sections_integralClosure ν₂ hn₂ U₂ hd₂ hp₂ V)
  refine ⟨(asIso φ₁).symm ≪≫ asIso φ₂, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc]
  rw [U.ι.normalizationDesc_comp _ _ hg₂, ← U.ι.normalizationDesc_comp _ _ hg₁, IsIso.inv_hom_id_assoc]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.IsNormalization
