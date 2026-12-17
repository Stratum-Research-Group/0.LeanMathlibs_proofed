import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.BoundaryNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CoherentIdealOfIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.ChartSections
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {Y : Scheme.{u}} (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) [IsOpenImmersion χB.c]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage : Y.Opens := χB.c ''ᵁ ⊤

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.isAffineOpen_chartImage : IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB) :=
  (isAffineOpen_top (Spec (CommRingCat.of (χB.S ⧸ Ideal.span {χB.C.equation p})))).image_of_isOpenImmersion χB.c

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSections : χB.S →+* Γ(Y, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB) :=
  (χB.c.appIso ⊤).inv.hom.comp ((Scheme.ΓSpecIso (CommRingCat.of (χB.S ⧸ Ideal.span {χB.C.equation p}))).inv.hom.comp
    (Ideal.Quotient.mk _))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSections_surjective : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSections χB) := by
  have h1 := ConcreteCategory.bijective_of_isIso (χB.c.appIso ⊤).inv
  have h2 := ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of (χB.S ⧸ Ideal.span {χB.C.equation p}))).inv
  exact h1.2.comp (h2.2.comp Ideal.Quotient.mk_surjective)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSections_eq_zero_iff {s : χB.S} : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSections χB s = 0 ↔ s ∈ Ideal.span {χB.C.equation p} := by
  have h1 := ConcreteCategory.bijective_of_isIso (χB.c.appIso ⊤).inv
  have h2 := ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of (χB.S ⧸ Ideal.span {χB.C.equation p}))).inv
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h
    apply h2.1
    apply h1.1
    rw [map_zero, map_zero]
    exact h
  · intro h
    show ((χB.c.appIso ⊤).inv.hom.comp ((Scheme.ΓSpecIso _).inv.hom.comp (Ideal.Quotient.mk _))) s = 0
    simp only [RingHom.comp_apply, h, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.presheaf_map_app_map_eq_app_top {X Z : Scheme.{u}} (f : X ⟶ Z) {W : Z.Opens} (hW : W = ⊤) (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ W) :
    Z.presheaf.map (eqToHom hW).op ≫ f.app W ≫ X.presheaf.map (homOfLE e).op = f.appTop := by
  subst hW
  simp only [eqToHom_refl, op_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have h1 : X.presheaf.map (homOfLE e).op = 𝟙 Γ(X, ⊤) := X.presheaf.map_id (op (⊤ : X.Opens))
  calc f.app ⊤ ≫ X.presheaf.map (homOfLE e).op = f.app ⊤ ≫ 𝟙 Γ(X, ⊤) := by rw [h1]
    _ = f.appTop := Category.comp_id _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.globalSectionsSpecIso_inv_hom_apply (R : CommRingCat.{u}) (y : Γ(Spec R, ⊤)) :
    (Scheme.ΓSpecIso R).inv.hom ((Scheme.ΓSpecIso R).hom.hom y) = y := by
  rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSections_eval {T : CommRingCat.{u}} (φ : CommRingCat.of (χB.S ⧸ Ideal.span {χB.C.equation p}) ⟶ T)
    (hU : (Spec.map φ ≫ χB.c) ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB = ⊤) (s : χB.S) :
    (Scheme.ΓSpecIso T).hom.hom (((Spec T).presheaf.map (homOfLE hU.ge).op).hom
      (((Spec.map φ ≫ χB.c).app (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB)).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSections χB s))) = φ.hom (Ideal.Quotient.mk _ s) := by
  have e : (⊤ : (Spec T).Opens) ≤ (Spec.map φ ≫ χB.c) ⁻¹ᵁ (χB.c ''ᵁ ⊤) := hU.ge
  have key : (χB.c.appIso ⊤).inv ≫ (Spec.map φ ≫ χB.c).appLE (χB.c ''ᵁ ⊤) ⊤ e = (Spec.map φ).appTop := by
    rw [Scheme.Hom.comp_appLE, Scheme.Hom.appIso_inv_app_assoc]
    simp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.presheaf_map_app_map_eq_app_top (Spec.map φ) (W := χB.c ⁻¹ᵁ χB.c ''ᵁ ⊤) _ e
  have h2 : (Scheme.ΓSpecIso T).hom.hom (((Spec T).presheaf.map (homOfLE hU.ge).op).hom
      (((Spec.map φ ≫ χB.c).app (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB)).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSections χB s))) = (Scheme.ΓSpecIso T).hom.hom
      (((χB.c.appIso ⊤).inv ≫ (Spec.map φ ≫ χB.c).appLE (χB.c ''ᵁ ⊤) ⊤ e).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (χB.S ⧸ Ideal.span {χB.C.equation p}))).inv.hom (Ideal.Quotient.mk _ s))) := rfl
  rw [h2, key, ← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply,
    ← CommRingCat.comp_apply (Scheme.ΓSpecIso _).inv, Iso.inv_hom_id]
  rfl

end

section
variable {p : ℕ} [Fact p.Prime] {Y : Scheme.{u}} (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) [IsOpenImmersion χB.c] (UB : Y.Opens)
  [IsIntegral UB]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen : (UB : Scheme.{u}).Opens := UB.ι ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.isAffineOpen_chartImageInOpen (hsub : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB ≤ UB) : IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.isAffineOpen_chartImage χB).preimage_of_isOpenImmersion UB.ι (by rwa [Scheme.Opens.opensRange_ι])

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen : χB.S →+* Γ((UB : Scheme.{u}), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) := (UB.ι.app (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB)).hom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSections χB)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.open_ι_app_bijective (hsub : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB ≤ UB) : Function.Bijective (UB.ι.app (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB)).hom := by
  have hr : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB ≤ UB.ι.opensRange := by rwa [Scheme.Opens.opensRange_ι]
  have h := Scheme.Hom.app_invApp' UB.ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB) hr
  have e : UB.ι.app (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB) = Y.presheaf.map (eqToHom (Opens.ext <| by
      simpa [Set.image_preimage_eq_inter_range] using hr)).op ≫ (UB.ι.appIso (UB.ι ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB)).hom := by
    rw [← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [e, CommRingCat.hom_comp, RingHom.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso _).comp (ConcreteCategory.bijective_of_isIso _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen_surjective (hsub : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB ≤ UB) : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen χB UB) :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.open_ι_app_bijective χB UB hsub).2.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSections_surjective χB)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen_eq_zero_iff (hsub : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB ≤ UB) {s : χB.S} : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen χB UB s = 0 ↔ s ∈ Ideal.span {χB.C.equation p} := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSections_eq_zero_iff χB]
  constructor
  · intro h
    apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.open_ι_app_bijective χB UB hsub).1
    rw [map_zero]; exact h
  · intro h
    show (UB.ι.app (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB)).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSections χB s) = 0
    rw [h, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.ideal_chartImageInOpen_eq_span (hsub : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB ≤ UB) (I : Y.IdealSheafData) (g : χB.S)
    (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χB.c) = (Ideal.span {Ideal.Quotient.mk (Ideal.span {χB.C.equation p}) g} : Set _)) :
    (I.comap UB.ι).ideal ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.isAffineOpen_chartImageInOpen χB UB hsub⟩ = Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen χB UB g} := by
  have hOB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB ∈ Y.affineOpens := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.isAffineOpen_chartImage χB
  set V : Y.affineOpens := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB, hOB⟩ with hV
  set F : (χB.S ⧸ Ideal.span {χB.C.equation p}) →+* Γ(Y, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB) :=
    (χB.c.appIso ⊤).inv.hom.comp (Scheme.ΓSpecIso (CommRingCat.of (χB.S ⧸ Ideal.span {χB.C.equation p}))).inv.hom
    with hF
  have hFb : Function.Bijective F :=
    (ConcreteCategory.bijective_of_isIso (χB.c.appIso ⊤).inv).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (χB.S ⧸ Ideal.span {χB.C.equation p}))).inv)
  have htB : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSections χB s = F (Ideal.Quotient.mk _ s) := fun _ => rfl
  have h2 := _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE I χB.c V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen _)
    (Scheme.Hom.preimage_image_eq χB.c ⊤).ge
  have h2' : (I.comap χB.c).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen _) = (I.ideal V).map (χB.c.appIso ⊤).hom.hom := by
    rw [h2, Scheme.Hom.appIso_hom']; rfl
  have hmem : ∀ z, F z ∈ I.ideal V ↔ z ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {χB.C.equation p}) g} := by
    intro z
    have hb : Function.Bijective (χB.c.appIso ⊤).hom.hom := ConcreteCategory.bijective_of_isIso _
    have e1 : F z ∈ I.ideal V ↔
        (χB.c.appIso ⊤).hom.hom (F z) ∈ (I.comap χB.c).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen _) := by
      rw [h2']
      exact ⟨fun h => Ideal.mem_map_of_mem _ h, fun h => by
        have h' : F z ∈ Ideal.comap (χB.c.appIso ⊤).hom.hom (Ideal.map (χB.c.appIso ⊤).hom.hom (I.ideal V)) := h
        exact (Ideal.comap_map_of_bijective _ hb).le h'⟩
    have e2 : (χB.c.appIso ⊤).hom.hom (F z) =
        (Scheme.ΓSpecIso (CommRingCat.of (χB.S ⧸ Ideal.span {χB.C.equation p}))).inv.hom z := by
      change (χB.c.appIso ⊤).hom.hom ((χB.c.appIso ⊤).inv.hom _) = _
      rw [← CommRingCat.comp_apply, Iso.inv_hom_id]; rfl
    rw [e1, e2, ← SetLike.mem_coe (x := z), ← hI]
    constructor
    · intro h
      exact ⟨_, h, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      have key : (Scheme.ΓSpecIso (CommRingCat.of (χB.S ⧸ Ideal.span {χB.C.equation p}))).inv.hom
          ((Scheme.ΓSpecIso (CommRingCat.of (χB.S ⧸ Ideal.span {χB.C.equation p}))).hom.hom y) = y :=
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.globalSectionsSpecIso_inv_hom_apply _ y
      simp only []
      rw [key]; exact hy
  have hOBid : I.ideal V = Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSections χB g} := by
    ext x
    obtain ⟨z, rfl⟩ := hFb.2 x
    rw [hmem, Ideal.mem_span_singleton', Ideal.mem_span_singleton', htB]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨F a, by rw [← map_mul, ha]⟩
    · rintro ⟨a, ha⟩
      obtain ⟨a', rfl⟩ := hFb.2 a
      exact ⟨a', hFb.1 (by rw [map_mul, ha])⟩
  have h1 := _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE I UB.ι V
    ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.isAffineOpen_chartImageInOpen χB UB hsub⟩ le_rfl
  have h3 : UB.ι.appLE (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) le_rfl = UB.ι.app (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB) := Scheme.Hom.appLE_eq_app _
  rw [h1, hOBid, Ideal.map_span, Set.image_singleton]
  erw [h3]
  rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.ChartSections
