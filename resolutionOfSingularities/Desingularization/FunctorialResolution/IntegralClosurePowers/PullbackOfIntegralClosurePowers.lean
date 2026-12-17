import Desingularization.FunctorialResolution.IntegralClosurePowers.IntegralClosurePowerSheaf
import Desingularization.FunctorialResolution.IntegralClosurePowers.GluingNormalizationCharts
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace Desingularization.FunctorialResolution.IntegralClosurePowers

theorem map_integralClosureIdeal_ringEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) (L : Ideal A) :
    (integralClosureIdeal L).map (e : A →+* B) = integralClosureIdeal (L.map (e : A →+* B)) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [mem_integralClosureIdeal_iff] at hx
    rw [Ideal.mem_comap, mem_integralClosureIdeal_iff]
    exact hx.map (e : A →+* B)
  · intro y hy
    rw [mem_integralClosureIdeal_iff] at hy
    have h1 := hy.map (e.symm : B →+* A)
    have hL : (L.map (e : A →+* B)).map (e.symm : B →+* A) = L := by
      have hid : ((e.symm : B →+* A).comp (e : A →+* B)) = RingHom.id A := by
        ext x; simp
      rw [Ideal.map_map, hid, Ideal.map_id]
    rw [hL] at h1
    have h2 : e.symm y ∈ integralClosureIdeal L := (mem_integralClosureIdeal_iff L _).2 h1
    have h3 := Ideal.mem_map_of_mem (e : A →+* B) h2
    simpa using h3

theorem isIso_appLE_of_image_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (V : Y.Opens)
    (hV : f ''ᵁ ⊤ = V) (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ V) : IsIso (f.appLE V ⊤ e) := by
  subst hV
  rw [← Scheme.Hom.appIso_hom']
  infer_instance

theorem fromSpec_appLE_top_eq {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (e : (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U) :
    hU.fromSpec.appLE U ⊤ e = (Scheme.ΓSpecIso Γ(X, U)).inv := by
  rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  convert Category.comp_id (Scheme.ΓSpecIso Γ(X, U)).inv
  exact (congrArg (Spec Γ(X, U)).presheaf.map (Subsingleton.elim _ _)).trans
    ((Spec Γ(X, U)).presheaf.map_id _)

theorem map_integralClosureIdeal_pow_of_comp_eq {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (L : Ideal A) (f : A →+* B) (g : A →+* C) (eψ : B ≃+* D) (eΓ : C ≃+* D)
    (hc : eψ.toRingHom.comp f = eΓ.toRingHom.comp g) (d : ℕ) :
    (integralClosureIdeal ((L.map f) ^ d)).map eψ.toRingHom = (integralClosureIdeal ((L.map g) ^ d)).map eΓ.toRingHom := by
  simp only [RingEquiv.toRingHom_eq_coe] at hc ⊢
  rw [map_integralClosureIdeal_ringEquiv, map_integralClosureIdeal_ringEquiv, Ideal.map_pow, Ideal.map_pow,
    Ideal.map_map, Ideal.map_map, hc]

variable {S W : Scheme.{u}} (π : W ⟶ S) [QuasiCompact π] [QuasiSeparated π]

theorem normalizationChart_comp_fromNormalization (U : S.affineOpens) :
    letI := (π.app U).hom.toAlgebra
    normalizationChart π U ≫ π.fromNormalization = Spec.map (CommRingCat.ofHom
      (algebraMap Γ(S, U) (integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens))))) ≫ U.2.fromSpec := by
  exact π.ι_fromNormalization U

theorem appLE_specMap_comp_fromSpec {B : CommRingCat.{u}} {X : Scheme.{u}} {U : X.Opens}
    (hA : IsAffineOpen U) (φ : Γ(X, U) ⟶ B)
    (e' : (⊤ : (Spec B).Opens) ≤ (Spec.map φ ≫ hA.fromSpec) ⁻¹ᵁ U) :
    ((Spec.map φ ≫ hA.fromSpec).appLE U ⊤ e') = φ ≫ (Scheme.ΓSpecIso B).inv := by
  rw [← Scheme.Hom.appLE_comp_appLE _ _ U ⊤ ⊤ hA.fromSpec_preimage_self.ge le_top,
    fromSpec_appLE_top_eq]
  have h : (Spec.map φ).appLE ⊤ ⊤ le_top = (Spec.map φ).appTop := by
    simp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rw [h, ← Scheme.ΓSpecIso_inv_naturality]

private theorem appLE_congr_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V (h ▸ e) := by
  subst h; rfl

theorem normalizationChart_appLE_comp_eq (U : S.affineOpens)
    (e : (⊤ : (Spec (CommRingCat.of (letI := (π.app U).hom.toAlgebra;
        integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens))))).Opens) ≤
      normalizationChart π U ⁻¹ᵁ (π.fromNormalization ⁻¹ᵁ (U : S.Opens))) :
    letI := (π.app U).hom.toAlgebra
    ((normalizationChart π U).appLE (π.fromNormalization ⁻¹ᵁ (U : S.Opens)) ⊤ e).hom.comp
      (π.fromNormalization.appLE U (π.fromNormalization ⁻¹ᵁ (U : S.Opens)) le_rfl).hom =
      (Scheme.ΓSpecIso (CommRingCat.of (integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens))))).inv.hom.comp
        (algebraMap Γ(S, U) (integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens)))) := by
  rw [← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE,
    appLE_congr_of_eq (normalizationChart_comp_fromNormalization π U)]
  exact congrArg CommRingCat.Hom.hom (appLE_specMap_comp_fromSpec U.2 _ _)

theorem comap_integralClosurePow_normalizationChart (K : S.IdealSheafData) (d : ℕ) (U : S.affineOpens) :
    letI := (π.app U).hom.toAlgebra
    (integralClosurePow (K.comap π.fromNormalization) d).comap (normalizationChart π U) =
      Desingularization.Blowup.specIdealSheaf (integralClosureIdeal ((K.ideal U).map
        (algebraMap Γ(S, U) (integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens)))) ^ d)) := by
  letI := (π.app U).hom.toAlgebra
  apply Scheme.IdealSheafData.ext_of_isAffine
  have hVaff : IsAffineOpen (π.fromNormalization ⁻¹ᵁ (U : S.Opens)) := by
    rw [Scheme.Hom.fromNormalization_preimage]
    exact isAffineOpen_opensRange (normalizationChart π U)
  let V : π.normalization.affineOpens := ⟨_, hVaff⟩
  have e : (⊤ : (Spec (CommRingCat.of (integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens))))).Opens) ≤
      normalizationChart π U ⁻¹ᵁ (π.fromNormalization ⁻¹ᵁ (U : S.Opens)) := by
    rw [Scheme.Hom.fromNormalization_preimage]
    exact (Scheme.Hom.preimage_opensRange _).ge
  have hV : normalizationChart π U ''ᵁ ⊤ = π.fromNormalization ⁻¹ᵁ (U : S.Opens) := by
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.fromNormalization_preimage]
    rfl
  haveI := isIso_appLE_of_image_eq (normalizationChart π U) _ hV e
  rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ _ V ⟨⊤, isAffineOpen_top _⟩ e,
    Desingularization.Blowup.specIdealSheaf_ideal_top]
  have h2 : (integralClosurePow (K.comap π.fromNormalization) d).ideal V =
      integralClosureIdeal (((K.ideal U).map (π.fromNormalization.appLE U V le_rfl).hom) ^ d) := by
    rw [integralClosurePow_ideal, Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ _ U V le_rfl]
  refine (congrArg (Ideal.map _) h2).trans ?_
  exact map_integralClosureIdeal_pow_of_comp_eq (K.ideal U) _ _
    (asIso ((normalizationChart π U).appLE _ ⊤ e)).commRingCatIsoToRingEquiv
    (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv
    (normalizationChart_appLE_comp_eq π U e) d

end Desingularization.FunctorialResolution.IntegralClosurePowers
