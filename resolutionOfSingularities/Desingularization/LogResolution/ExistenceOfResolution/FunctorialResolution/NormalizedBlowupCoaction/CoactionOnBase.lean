import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.AffinePreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.SectionsOverSpec
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.TorsorRingLifts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.CoactionOnBase
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_coaction_on_base {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ E.EE} {t} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOf E Er q t)
    (U : E.EE.affineOpens) :
    ∃ ρA : Γ(Er.EE, q ⁻¹ᵁ U.1) →+* LaurentPolynomial Γ(Er.EE, q ⁻¹ᵁ U.1),
      (∀ g, ρA (q.app U.1 g) = AddMonoidAlgebra.single 0 (q.app U.1 g)) ∧
      ρA (Er.EE.presheaf.map (homOfLE le_top).op Er.T') =
        AddMonoidAlgebra.single 1 (Er.EE.presheaf.map (homOfLE le_top).op Er.T') ∧
      ρA (Er.EE.presheaf.map (homOfLE le_top).op Er.w) =
        AddMonoidAlgebra.single (-(Er.r0 : ℤ)) (Er.EE.presheaf.map (homOfLE le_top).op Er.w) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.isAffineHom_of_isUpOf h
  have hA : IsAffineOpen (q ⁻¹ᵁ U.1) := U.2.preimage q
  set A := Γ(Er.EE, q ⁻¹ᵁ U.1)
  let C := LaurentPolynomial A
  let Y := Spec (CommRingCat.of C)
  let iT : C →+* Γ(Y, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom
  let pr : Y ⟶ Er.EE := Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : A →+* C)) ≫ hA.fromSpec
  have hpr : ∀ x : Γ(Er.EE, ⊤), pr.appTop x =
      iT (LaurentPolynomial.C (Er.EE.presheaf.map (homOfLE le_top).op x)) :=
    fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_top_spec_map_fromSpec hA _ x
  let g0 : Y ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p)) := pr ≫ t
  let uT : Γ(Y, ⊤)ˣ :=
    ((LaurentPolynomial.isUnit_T (-(Er.r0 : ℤ)) : IsUnit (LaurentPolynomial.T _ : C)).map iT).unit
  let tw : Y ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorMorphism Y ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSectionsHom g0).comp (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p)))
      (g0.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0) * iT (LaurentPolynomial.T 1)) (uT * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorUnit g0)
  have htw0 : tw.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0) = g0.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0) * iT (LaurentPolynomial.T 1) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorMorphism_rootCoord _ _ _ _
  have htw1 : tw.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1) =
      iT (LaurentPolynomial.T (-(Er.r0 : ℤ))) * g0.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorMorphism_unitCoord _ _ _ _
  have hcompat : (pr ≫ q) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E = tw ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p Er.r0 := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.affineLine_hom_ext
    have e1 : (pr ≫ q) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E = g0 ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p Er.r0 := by
      rw [Category.assoc, h.1.w, ← Category.assoc]
    rw [e1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerMap_globalSections_affineLineCoord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerMap_globalSections_affineLineCoord, htw0, htw1, mul_pow]
    have : iT (LaurentPolynomial.T 1) ^ Er.r0 * iT (LaurentPolynomial.T (-(Er.r0 : ℤ))) = 1 := by
      rw [← map_pow, ← map_mul, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
      simp
    linear_combination (g0.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0) ^ Er.r0 * g0.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1)) * this.symm
  let α : Y ⟶ Er.EE := h.1.lift (pr ≫ q) tw hcompat
  have hαq : α ≫ q = pr ≫ q := h.1.lift_fst _ _ _
  have hαt : α ≫ t = tw := h.1.lift_snd _ _ _
  have hrange : Set.range α.base ⊆ Set.range hA.fromSpec.base := by
    rintro _ ⟨y, rfl⟩
    rw [hA.range_fromSpec]
    show q.base (α.base y) ∈ U.1
    have e := congrArg (fun f : Y ⟶ E.EE => f.base y) hαq
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at e
    rw [e]
    have hm : hA.fromSpec.base ((Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : A →+* C))).base y) ∈
        (q ⁻¹ᵁ U.1 : Set Er.EE) := by rw [← hA.range_fromSpec]; exact ⟨_, rfl⟩
    exact hm
  let α' : Y ⟶ Spec A := IsOpenImmersion.lift hA.fromSpec α hrange
  have hα' : α' ≫ hA.fromSpec = α := IsOpenImmersion.lift_fac _ _ _
  let ρ0 : A ⟶ CommRingCat.of C := Spec.preimage α'
  have hρ0 : Spec.map ρ0 = α' := Spec.map_preimage α'
  have iTinj : Function.Injective iT := fun a b hab => by
    have := congrArg (Scheme.ΓSpecIso (CommRingCat.of C)).hom.hom hab
    simpa [iT] using this
  have hαx : ∀ x : Γ(Er.EE, ⊤),
      α.appTop x = iT (ρ0.hom (Er.EE.presheaf.map (homOfLE le_top).op x)) := by
    intro x
    rw [← hα', ← hρ0]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_top_spec_map_fromSpec hA ρ0.hom x
  have hg0 : ∀ c, g0.appTop c = pr.appTop (t.appTop c) := fun c => by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  refine ⟨ρ0.hom, fun g => ?_, ?_, ?_⟩
  · have e : (α' ≫ hA.fromSpec) ≫ q = pr ≫ q := by rw [hα', hαq]
    rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec q U.2 hA le_rfl, Category.assoc,
      ← IsAffineOpen.SpecMap_appLE_fromSpec q U.2 hA le_rfl, ← Category.assoc, ← Category.assoc, ← hρ0,
      ← Spec.map_comp, ← Spec.map_comp] at e
    have hU : IsAffineOpen U.1 := U.2
    have e2 := Spec.map_injective ((cancel_mono (IsAffineOpen.fromSpec hU)).mp e)
    have e3 := congrArg (fun φ => φ.hom g) e2
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at e3
    rw [← Scheme.Hom.app_eq_appLE] at e3
    rw [e3, LaurentPolynomial.single_eq_C]
    rfl
  · apply iTinj
    rw [← hαx, h.2.1, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hαt, htw0, hg0, ← h.2.1]
    rw [hpr, ← map_mul, ← LaurentPolynomial.single_eq_C_mul_T]
  · apply iTinj
    rw [← hαx, h.2.2.1, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hαt, htw1, hg0, ← h.2.2.1]
    rw [hpr, ← map_mul, mul_comm, ← LaurentPolynomial.single_eq_C_mul_T]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.CoactionOnBase
