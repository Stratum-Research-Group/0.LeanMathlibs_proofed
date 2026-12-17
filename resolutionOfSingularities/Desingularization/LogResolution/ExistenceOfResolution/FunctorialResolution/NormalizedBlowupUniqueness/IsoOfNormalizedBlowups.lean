import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.IrreducibleAffineOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.NormalizationOfOpen
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationUniqueness.NormalizationUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.IsoOfNormalizedBlowups
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.isReduced_of_normal {X : Scheme.{u}} (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X) : IsReduced X := by
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    have := (hN x).1
    infer_instance
  exact isReduced_of_isReduced_stalk X

set_option backward.isDefEq.respectTransparency false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.isIso_normalizationOfOpenToSource {P B : Scheme.{u}} (ν : P ⟶ B) [IsIntegralHom ν] (D : P.Opens)
    [QuasiCompact (D.ι ≫ ν)] [QuasiSeparated (D.ι ≫ ν)] [IsLocallyNoetherian P] [IsReduced P]
    (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme P) (hD : Dense (D : Set P)) : IsIso (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.normalizationOfOpenToSource ν D) := by
  have hcov : ⨆ i : {U : P.affineOpens // IsIrreducible ((U : P.Opens) : Set P)},
      (i.1 : P.Opens) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨U, hx, hirr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.exists_irreducible_affineOpen_of_domain_stalk x (hN x).1
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨U, hirr⟩, hx⟩
  rw [← MorphismProperty.isomorphisms.iff,
    HasAffineProperty.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
      (Q := fun X _ f _ ↦ IsAffine X ∧ IsIso f.appTop)
      (fun i : {U : P.affineOpens // IsIrreducible ((U : P.Opens) : Set P)} => i.1) hcov]
  intro i
  refine ⟨IsAffineHom.isAffine_preimage _ i.1.2, ?_⟩
  rw [morphismRestrict_appTop]
  have hkey : ∀ V : P.Opens, V = (i.1 : P.Opens) → IsIso ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.normalizationOfOpenToSource ν D).app V) := by
    rintro V rfl
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.normalizationOfOpenToSource_app_bijective ν D hN hD _ i.1.2 i.2)
  have := hkey _ (Scheme.Opens.ι_image_top _)
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.exists_lift_to_normal_of_isIso_restrict {P1 P2 B : Scheme.{u}} (ν1 : P1 ⟶ B) (ν2 : P2 ⟶ B) [IsIntegralHom ν1]
    [IsIntegralHom ν2] [IsLocallyNoetherian P1] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme P1) (V : B.Opens)
    [IsIso (ν2 ∣_ V)] (hd : Dense ((ν1 ⁻¹ᵁ V : P1.Opens) : Set P1)) :
    ∃ φ : P1 ⟶ P2, φ ≫ ν2 = ν1 := by
  have : IsReduced P1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.isReduced_of_normal hN
  set D := ν1 ⁻¹ᵁ V with hDdef
  let a : (D : Scheme.{u}) ⟶ P2 := (ν1 ∣_ V) ≫ inv (ν2 ∣_ V) ≫ (ν2 ⁻¹ᵁ V).ι
  have ha : D.ι ≫ ν1 = a ≫ ν2 := by
    simp only [a, Category.assoc]
    rw [← morphismRestrict_ι ν1 V, ← morphismRestrict_ι ν2 V, IsIso.inv_hom_id_assoc]
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.isIso_normalizationOfOpenToSource ν1 D hN hd
  refine ⟨inv (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.normalizationOfOpenToSource ν1 D) ≫ (D.ι ≫ ν1).normalizationDesc a ν2 ha, ?_⟩
  rw [Category.assoc, Scheme.Hom.normalizationDesc_comp, IsIso.inv_comp_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.normalizationOfOpenToSource,
    Scheme.Hom.normalizationDesc_comp]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.dense_preimage_of_dense_of_isIso_restrict {P B : Scheme.{u}} (ν : P ⟶ B) (U : B.Opens) [IsIso (ν ∣_ U)]
    (hU : Dense ((ν ⁻¹ᵁ U : P.Opens) : Set P)) (W : B.Opens) (hW : Dense (W : Set B)) :
    Dense ((ν ⁻¹ᵁ W : P.Opens) : Set P) := by
  rw [dense_iff_inter_open]
  intro O hO hne
  obtain ⟨p, hpO, hpU⟩ := hU.inter_open_nonempty O hO hne
  have hS1 : IsOpen ((ν ⁻¹ᵁ U).ι ⁻¹' O) := hO.preimage (ν ⁻¹ᵁ U).ι.continuous
  have hg : IsOpenMap (ν ∣_ U) := (ν ∣_ U).isOpenEmbedding.isOpenMap
  have hW' : Dense (U.ι ⁻¹' (W : Set B)) := hW.preimage U.ι.isOpenEmbedding.isOpenMap
  obtain ⟨z, ⟨s, hs, rfl⟩, hzW⟩ := hW'.inter_open_nonempty _ (hg _ hS1)
    ⟨(ν ∣_ U) ⟨p, hpU⟩, ⟨p, hpU⟩, hpO, rfl⟩
  refine ⟨(ν ⁻¹ᵁ U).ι s, hs, ?_⟩
  show ν ((ν ⁻¹ᵁ U).ι s) ∈ W
  rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply]
  exact hzW

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.exists_iso_of_isNormalizedBlowup {S P1 P2 : Scheme.{u}} {π1 : P1 ⟶ S} {π2 : P2 ⟶ S} {I : S.IdealSheafData}
    (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π1 I) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π2 I) [IsLocallyNoetherian P1] [IsLocallyNoetherian P2] :
    ∃ θ : P1 ⟶ P2, θ ≫ π2 = π1 ∧ IsIso θ := by
  obtain ⟨B1, b1, ν1, hb1, hν1, hf1, hN1, U1, hU1d, hU1i, hU1W⟩ := h1
  obtain ⟨B2, b2, ν2, hb2, hν2, hf2, hN2, U2, hU2d, hU2i, hU2W⟩ := h2
  obtain ⟨e, he, -⟩ := hb2.2 B1 b1 hb1.1
  obtain ⟨e', he', -⟩ := hb1.2 B2 b2 hb2.1
  have hee' : e ≫ e' = 𝟙 _ :=
    (hb1.2 B1 b1 hb1.1).unique (by rw [Category.assoc, he', he]) (Category.id_comp _)
  have he'e : e' ≫ e = 𝟙 _ :=
    (hb2.2 B2 b2 hb2.1).unique (by rw [Category.assoc, he, he']) (Category.id_comp _)
  have : IsIso e := ⟨e', hee', he'e⟩
  have : IsIso e' := ⟨e, he'e, hee'⟩
  have := hf1
  have := hf2
  have := hU1i
  have := hU2i
  have : IsReduced P1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.isReduced_of_normal hN1
  have : IsReduced P2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.isReduced_of_normal hN2
  obtain ⟨φ, hφ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.exists_lift_to_normal_of_isIso_restrict (ν1 ≫ e) ν2 hN1 U2
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.dense_preimage_of_dense_of_isIso_restrict ν1 U1 hU1W (e ⁻¹ᵁ U2) (hU2d.preimage e.isOpenEmbedding.isOpenMap))
  obtain ⟨ψ, hψ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.exists_lift_to_normal_of_isIso_restrict (ν2 ≫ e') ν1 hN2 U1
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.dense_preimage_of_dense_of_isIso_restrict ν2 U2 hU2W (e' ⁻¹ᵁ U1) (hU1d.preimage e'.isOpenEmbedding.isOpenMap))
  have h12 : φ ≫ ψ = 𝟙 P1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationUniqueness.eq_id_of_comp_eq_of_isIso_restrict_dense ν1 U1 hU1W _
    (by rw [Category.assoc, hψ, ← Category.assoc, hφ, Category.assoc, hee', Category.comp_id])
  have h21 : ψ ≫ φ = 𝟙 P2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationUniqueness.eq_id_of_comp_eq_of_isIso_restrict_dense ν2 U2 hU2W _
    (by rw [Category.assoc, hφ, ← Category.assoc, hψ, Category.assoc, he'e, Category.comp_id])
  refine ⟨φ, ?_, ⟨ψ, h12, h21⟩⟩
  rw [← hν2, ← Category.assoc, hφ, Category.assoc, he, hν1]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.IsoOfNormalizedBlowups
