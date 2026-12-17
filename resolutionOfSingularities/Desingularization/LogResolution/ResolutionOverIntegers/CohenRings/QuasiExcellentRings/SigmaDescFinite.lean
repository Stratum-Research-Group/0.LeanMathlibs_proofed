import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ConductorBlowupProperties
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.SigmaDescIsFinite

theorem of_isAffine {ι : Type u} [Finite ι] {Y : Scheme.{u}} [IsAffine Y] {X : ι → Scheme.{u}}
    (ν : ∀ i, X i ⟶ Y) (hν : ∀ i, IsFinite (ν i)) : IsFinite (Sigma.desc ν) := by
  have hX : ∀ i, IsAffine (X i) := fun i => isAffine_of_isAffineHom (ν i)
  let R : ι → CommRingCat.{u} := fun i => Γ(X i, ⊤)
  let φ : Γ(Y, ⊤) →+* (Π i, R i) := RingHom.pi (fun i => (ν i).appTop.hom)
  have key : Sigma.desc ν = Limits.Sigma.map (fun i => (X i).isoSpec.hom) ≫ sigmaSpec R ≫
      Spec.map (CommRingCat.ofHom φ) ≫ Y.isoSpec.inv := by
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [Sigma.ι_desc, Sigma.ι_map_assoc, ι_sigmaSpec_assoc, ← Spec.map_comp_assoc]
    have hev : CommRingCat.ofHom φ ≫ CommRingCat.ofHom (Pi.evalRingHom (fun i => R i) i) =
        (ν i).appTop := by
      ext x; rfl
    rw [hev]
    rw [Scheme.isoSpec_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  have hfin : φ.Finite := by
    let _ : ∀ i, Algebra Γ(Y, ⊤) (R i) := fun i => ((ν i).appTop.hom).toAlgebra
    have : ∀ i, Module.Finite Γ(Y, ⊤) (R i) := fun i => (ν i).finite_appTop
    have hpi : Module.Finite Γ(Y, ⊤) (Π i, R i) := Module.Finite.pi
    exact hpi
  have : IsFinite (Spec.map (CommRingCat.ofHom φ)) := (IsFinite.SpecMap_iff _).mpr hfin
  have : IsIso (Limits.Sigma.map fun i => (X i).isoSpec.hom) :=
    (Sigma.mapIso fun i => (X i).isoSpec).isIso_hom
  rw [key]
  infer_instance

theorem isColimit_cofan_preimage_sigmaDesc {ι : Type u} {Y : Scheme.{u}} {X : ι → Scheme.{u}} (ν : ∀ i, X i ⟶ Y)
    (U : Y.Opens) :
    Nonempty (IsColimit (Cofan.mk ((Sigma.desc ν) ⁻¹ᵁ U).toScheme
      (fun i => Sigma.ι X i ∣_ ((Sigma.desc ν) ⁻¹ᵁ U)))) := by
  apply nonempty_isColimit_cofanMk_of
  · rw [eq_top_iff]
    rintro x -
    obtain ⟨⟨i, y⟩, hy⟩ := (sigmaMk X).surjective x.1
    rw [sigmaMk_mk] at hy
    have hyV : y ∈ (Sigma.ι X i) ⁻¹ᵁ ((Sigma.desc ν) ⁻¹ᵁ U) := by
      change Sigma.ι X i y ∈ (Sigma.desc ν) ⁻¹ᵁ U
      rw [hy]; exact x.2
    simp only [TopologicalSpace.Opens.mem_iSup]
    refine ⟨i, ⟨y, hyV⟩, Subtype.ext ?_⟩
    exact (morphismRestrict_base_coe _ _ _).trans hy
  · intro a b hab
    rw [Function.onFun, disjoint_iff, eq_bot_iff]
    rintro _ ⟨⟨y, rfl⟩, ⟨z, hz⟩⟩
    have h1 := congrArg Subtype.val hz
    simp only [morphismRestrict_base_coe] at h1
    have h2 := (sigmaι_eq_iff _ _ _ _ _).mp h1
    exact hab (congrArg Sigma.fst h2).symm

set_option backward.isDefEq.respectTransparency.types false in
theorem isFinite_sigmaDesc_restrict {ι : Type u} [Finite ι] {Y : Scheme.{u}} {X : ι → Scheme.{u}} (ν : ∀ i, X i ⟶ Y)
    (hν : ∀ i, IsFinite (ν i)) (U : Y.Opens) [IsAffine U] : IsFinite (Sigma.desc ν ∣_ U) := by
  obtain ⟨hc⟩ := isColimit_cofan_preimage_sigmaDesc ν U
  let e := hc.coconePointUniqueUpToIso (coproductIsCoproduct _)
  have hcomp : Sigma.desc ν ∣_ U =
      e.hom ≫ Sigma.desc (fun i => (Sigma.ι X i ∣_ ((Sigma.desc ν) ⁻¹ᵁ U)) ≫ Sigma.desc ν ∣_ U) := by
    refine Cofan.IsColimit.hom_ext hc _ _ fun i => ?_
    have h := hc.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct _) ⟨i⟩
    simp only [Cofan.mk_pt, Cofan.mk_ι_app] at h
    simp only [Cofan.mk_pt, e]
    rw [cofan_mk_inj, reassoc_of% h, Sigma.ι_desc]
  have hi : ∀ i, IsFinite ((Sigma.ι X i ∣_ ((Sigma.desc ν) ⁻¹ᵁ U)) ≫ Sigma.desc ν ∣_ U) := by
    intro i
    rw [← morphismRestrict_comp]
    have : IsFinite (Sigma.ι X i ≫ Sigma.desc ν) := by rw [Sigma.ι_desc]; exact hν i
    exact IsZariskiLocalAtTarget.restrict (P := @IsFinite) this U
  have : IsFinite (Sigma.desc fun i => (Sigma.ι X i ∣_ ((Sigma.desc ν) ⁻¹ᵁ U)) ≫ Sigma.desc ν ∣_ U) :=
    of_isAffine _ hi
  rw [hcomp]
  infer_instance

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.SigmaDescIsFinite

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

set_option backward.isDefEq.respectTransparency.types false in
theorem sigmaDescIsFinite : SigmaDescIsFinite.{u} := by
  intro ι _ Y X ν hν
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsFinite)
    (fun U : Y.affineOpens => (U : Y.Opens)) (iSup_affineOpens_eq_top Y) fun U => ?_
  have : IsAffine (U : Y.Opens) := U.2
  exact SigmaDescIsFinite.isFinite_sigmaDesc_restrict ν hν U

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
