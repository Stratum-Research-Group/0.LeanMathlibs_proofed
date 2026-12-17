import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.IntegralClosurePowSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.NormalizationChartCover
open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts

theorem map_integralClosureIdeal_ringEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) (L : Ideal A) :
    (integralClosureIdeal L).map (e : A →+* B) = integralClosureIdeal (L.map (e : A →+* B)) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, mem_integralClosureIdeal_iff]
    exact ((mem_integralClosureIdeal_iff L x).mp hx).map (e : A →+* B)
  · intro y hy
    have h1 := ((mem_integralClosureIdeal_iff _ y).mp hy).map (e.symm : B →+* A)
    rw [Ideal.map_map] at h1
    have hc : (e.symm : B →+* A).comp (e : A →+* B) = RingHom.id A := by
      ext x; simp
    rw [hc, Ideal.map_id] at h1
    have : e (e.symm y) = y := e.apply_symm_apply y
    rw [← this]
    exact Ideal.mem_map_of_mem _ ((mem_integralClosureIdeal_iff L _).mpr h1)

theorem isIso_appLE_of_image_top_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (V : Y.Opens)
    (hV : f ''ᵁ ⊤ = V) (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ V) : IsIso (f.appLE V ⊤ e) := by
  subst hV
  rw [show f.appLE (f ''ᵁ ⊤) ⊤ e = (f.appIso ⊤).hom from (Scheme.Hom.appIso_hom' f ⊤).symm]
  infer_instance

theorem fromSpec_appLE_top_eq_ΓSpecIso_inv {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (e : (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U) :
    hU.fromSpec.appLE U ⊤ e = (Scheme.ΓSpecIso Γ(X, U)).inv := by
  rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  convert Category.comp_id _
  exact (Spec Γ(X, U)).presheaf.map_id _

theorem map_integralClosureIdeal_pow_eq_of_comp_eq {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (L : Ideal A) (f : A →+* B) (g : A →+* C) (eψ : B ≃+* D) (eΓ : C ≃+* D)
    (hc : eψ.toRingHom.comp f = eΓ.toRingHom.comp g) (d : ℕ) :
    (integralClosureIdeal ((L.map f) ^ d)).map eψ.toRingHom = (integralClosureIdeal ((L.map g) ^ d)).map eΓ.toRingHom := by
  have h1 := map_integralClosureIdeal_ringEquiv eψ ((L.map f) ^ d)
  have h2 := map_integralClosureIdeal_ringEquiv eΓ ((L.map g) ^ d)
  simp only [RingEquiv.toRingHom_eq_coe] at hc ⊢
  rw [h1, h2, Ideal.map_pow, Ideal.map_map, hc, Ideal.map_pow, Ideal.map_map]

variable {S W : Scheme.{u}} (π : W ⟶ S) [QuasiCompact π] [QuasiSeparated π]

theorem normalizationChart_comp (U : S.affineOpens) :
    letI := (π.app U).hom.toAlgebra
    normalizationChart π U ≫ π.fromNormalization = Spec.map (CommRingCat.ofHom
      (algebraMap Γ(S, U) (integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens))))) ≫ U.2.fromSpec :=
  π.ι_fromNormalization U

theorem appLE_specMap_comp_fromSpec {B : CommRingCat.{u}} {X : Scheme.{u}} {U : X.Opens}
    (hA : IsAffineOpen U) (φ : Γ(X, U) ⟶ B)
    (e' : (⊤ : (Spec B).Opens) ≤ (Spec.map φ ≫ hA.fromSpec) ⁻¹ᵁ U) :
    ((Spec.map φ ≫ hA.fromSpec).appLE U ⊤ e') = φ ≫ (Scheme.ΓSpecIso B).inv := by
  have e1 : (⊤ : (Spec Γ(X, U)).Opens) ≤ hA.fromSpec ⁻¹ᵁ U := hA.fromSpec_preimage_self.ge
  rw [← Scheme.Hom.appLE_comp_appLE _ hA.fromSpec U ⊤ ⊤ e1 le_top, fromSpec_appLE_top_eq_ΓSpecIso_inv]
  have hT : (Spec.map φ).appLE ⊤ ⊤ le_top =
      (Scheme.ΓSpecIso _).hom ≫ φ ≫ (Scheme.ΓSpecIso _).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact Scheme.ΓSpecIso_naturality _
  rw [hT, Iso.inv_hom_id_assoc]

theorem appLE_normalizationChart_eq (U : S.affineOpens)
    (e : (⊤ : (Spec (CommRingCat.of (letI := (π.app U).hom.toAlgebra;
        integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens))))).Opens) ≤
      normalizationChart π U ⁻¹ᵁ (π.fromNormalization ⁻¹ᵁ (U : S.Opens))) :
    letI := (π.app U).hom.toAlgebra
    ((normalizationChart π U).appLE (π.fromNormalization ⁻¹ᵁ (U : S.Opens)) ⊤ e).hom.comp
      (π.fromNormalization.appLE U (π.fromNormalization ⁻¹ᵁ (U : S.Opens)) le_rfl).hom =
      (Scheme.ΓSpecIso (CommRingCat.of (integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens))))).inv.hom.comp
        (algebraMap Γ(S, U) (integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens)))) := by
  let := (π.app U).hom.toAlgebra
  rw [← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
  have key : ∀ (g : Spec (CommRingCat.of (integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens)))) ⟶ S)
      (hg : g = Spec.map (CommRingCat.ofHom
        (algebraMap Γ(S, U) (integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens))))) ≫ U.2.fromSpec)
      (e' : (⊤ : (Spec (CommRingCat.of (integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens))))).Opens) ≤
        g ⁻¹ᵁ (U : S.Opens)),
      (g.appLE U ⊤ e').hom = (Scheme.ΓSpecIso (CommRingCat.of
        (integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens))))).inv.hom.comp
        (algebraMap Γ(S, U) (integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens)))) := by
    rintro g rfl e'
    rw [appLE_specMap_comp_fromSpec U.2]
    rfl
  exact key _ (normalizationChart_comp π U) _

theorem comap_integralClosurePow_normalizationChart (K : S.IdealSheafData) (d : ℕ) (U : S.affineOpens) :
    letI := (π.app U).hom.toAlgebra
    (integralClosurePow (K.comap π.fromNormalization) d).comap (normalizationChart π U) =
      Desingularization.Blowup.specIdealSheaf (integralClosureIdeal ((K.ideal U).map
        (algebraMap Γ(S, U) (integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens)))) ^ d)) := by
  let := (π.app U).hom.toAlgebra
  have hV : IsAffineOpen (π.fromNormalization ⁻¹ᵁ (U : S.Opens)) :=
    U.2.preimage π.fromNormalization
  have hfV : normalizationChart π U ''ᵁ ⊤ = π.fromNormalization ⁻¹ᵁ (U : S.Opens) := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact TopologicalSpace.Opens.ext (range_normalizationChart π U)
  have e : (⊤ : (Spec (CommRingCat.of (integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens))))).Opens) ≤
      normalizationChart π U ⁻¹ᵁ (π.fromNormalization ⁻¹ᵁ (U : S.Opens)) := by
    rw [← hfV]; intro x _; exact ⟨x, trivial, rfl⟩
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ (normalizationChart π U) ⟨_, hV⟩
      ⟨⊤, isAffineOpen_top _⟩ e, integralClosurePow_ideal (K.comap π.fromNormalization) d ⟨_, hV⟩]
  refine Eq.trans ?_ (Desingularization.Blowup.specIdealSheaf_ideal_top _).symm
  have hK := Scheme.IdealSheafData.comap_ideal_eq_map_appLE K π.fromNormalization U ⟨_, hV⟩ le_rfl
  simp only [hK]
  have hiso := isIso_appLE_of_image_top_eq (normalizationChart π U) _ hfV e
  let eψ := (asIso ((normalizationChart π U).appLE _ ⊤ e)).commRingCatIsoToRingEquiv
  let eΓ := (Scheme.ΓSpecIso (CommRingCat.of
    (integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens))))).symm.commRingCatIsoToRingEquiv
  have hc : eψ.toRingHom.comp (π.fromNormalization.appLE U
      (π.fromNormalization ⁻¹ᵁ (U : S.Opens)) le_rfl).hom =
      eΓ.toRingHom.comp
        (algebraMap Γ(S, U) (integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens)))) := by
    ext x
    exact RingHom.congr_fun (appLE_normalizationChart_eq π U e) x
  exact map_integralClosureIdeal_pow_eq_of_comp_eq (K.ideal U) _ _ eψ eΓ hc d

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts
