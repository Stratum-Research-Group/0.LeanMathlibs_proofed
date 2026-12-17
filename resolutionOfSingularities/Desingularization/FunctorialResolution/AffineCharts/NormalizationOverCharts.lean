import Mathlib
import Desingularization.FunctorialResolution.AffineCharts.IntegralClosureAndConductor
open AlgebraicGeometry CategoryTheory Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.FunctorialResolution.AffineCharts

theorem stalk_normal_of_mem_range {X : Scheme.{u}} {S : CommRingCat.{u}} (j : Spec S ⟶ X) [IsOpenImmersion j]
    (hS : IsLocallyNormal S) (x : X) (hx : x ∈ Set.range j.base) :
    IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) := by
  obtain ⟨z, rfl⟩ := hx
  let p : PrimeSpectrum S := z
  obtain ⟨hd, hi⟩ := @hS p.asIdeal p.isPrime
  let e1 : X.presheaf.stalk (j.base z) ≃+* (Spec S).presheaf.stalk z :=
    (asIso (j.stalkMap z)).commRingCatIsoToRingEquiv
  let e2 : (Spec S).presheaf.stalk z ≃+* Localization.AtPrime p.asIdeal :=
    (Spec.stalkIso S p).commRingCatIsoToRingEquiv
  let e := e1.trans e2
  exact ⟨e.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv e.symm⟩

set_option backward.isDefEq.respectTransparency false in
theorem isFinite_fromNormalization_of_cover {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    {ι : Type*} (V : ι → Y.Opens) (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = ⊤)
    (hfin : ∀ i, letI := (f.app (V i)).hom.toAlgebra
      Module.Finite Γ(Y, V i) (integralClosure Γ(Y, V i) Γ(X, f ⁻¹ᵁ V i))) :
    IsFinite f.fromNormalization := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsFinite) _ hcov]
  intro i
  let W : Y.affineOpens := ⟨V i, hV i⟩
  let e := IsOpenImmersion.isoOfRangeEq (f.fromNormalization ⁻¹ᵁ W.1).ι
    (f.normalizationOpenCover.f W) (by simpa using congr($(f.fromNormalization_preimage W).1))
  change IsFinite (f.fromNormalization ∣_ W.1)
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsFinite e.inv,
    ← MorphismProperty.cancel_right_of_respectsIso @IsFinite _ W.2.isoSpec.hom]
  have hφ : (f.normalizationDiagramMap.app (.op W.1)).hom.Finite := by
    let := (f.app (V i)).hom.toAlgebra
    have := hfin i
    change (algebraMap Γ(Y, V i) (integralClosure Γ(Y, V i) Γ(X, f ⁻¹ᵁ V i))).Finite
    exact RingHom.finite_algebraMap.mpr inferInstance
  convert! (IsFinite.SpecMap_iff _).mpr hφ
  rw [← cancel_mono W.2.fromSpec]
  simp [IsAffineOpen.isoSpec_hom, e, Scheme.Hom.ι_fromNormalization]

set_option backward.isDefEq.respectTransparency false in
theorem isIso_fromNormalization_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    {U : Y.Opens} (hU : IsAffineOpen U)
    (h : letI := (f.app U).hom.toAlgebra
      Function.Bijective (algebraMap Γ(Y, U) (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U)))) :
    IsIso (f.fromNormalization ∣_ U) := by
  let U' : Y.affineOpens := ⟨U, hU⟩
  let e := IsOpenImmersion.isoOfRangeEq (f.fromNormalization ⁻¹ᵁ U'.1).ι (f.normalizationOpenCover.f U')
      (by simpa using congr($(f.fromNormalization_preimage U').1))
  have key : e.inv ≫ (f.fromNormalization ∣_ U'.1) ≫ U'.2.isoSpec.hom =
      Spec.map (f.normalizationDiagramMap.app (.op U'.1)) := by
    rw [← cancel_mono U'.2.fromSpec]
    simp [IsAffineOpen.isoSpec_hom, e, Scheme.Hom.ι_fromNormalization]
  have hφ : IsIso (f.normalizationDiagramMap.app (.op U'.1)) := by
    let _ := (f.app U).hom.toAlgebra
    rw [ConcreteCategory.isIso_iff_bijective]
    exact h
  have hS : IsIso (Spec.map (f.normalizationDiagramMap.app (.op U'.1))) :=
    ⟨⟨Spec.map (inv (f.normalizationDiagramMap.app (.op U'.1))), by
      rw [← Spec.map_comp, IsIso.inv_hom_id, Spec.map_id], by
      rw [← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id]⟩⟩
  have h3 : f.fromNormalization ∣_ U'.1 =
      e.hom ≫ (e.inv ≫ (f.fromNormalization ∣_ U'.1) ≫ U'.2.isoSpec.hom) ≫ U'.2.isoSpec.inv := by
    simp
  rw [h3, key]
  infer_instance

theorem range_spec_map_iso_comp {R S : CommRingCat.{u}} {X : Scheme.{u}} (e : R ≅ S) (j : Spec R ⟶ X) :
    Set.range (Spec.map e.hom ≫ j).base = Set.range j.base := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨z, rfl⟩
    refine ⟨(Spec.map e.inv).base z, ?_⟩
    have key : Spec.map e.inv ≫ (Spec.map e.hom ≫ j) = j := by
      rw [← Category.assoc, ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id, Category.id_comp]
    exact congrArg (fun φ => φ.base z) key

theorem isOpenImmersion_spec_map_iso_comp {R S : CommRingCat.{u}} {X : Scheme.{u}} (e : R ≅ S) (j : Spec R ⟶ X)
    [IsOpenImmersion j] : IsOpenImmersion (Spec.map e.hom ≫ j) := inferInstance

end Desingularization.FunctorialResolution.AffineCharts
