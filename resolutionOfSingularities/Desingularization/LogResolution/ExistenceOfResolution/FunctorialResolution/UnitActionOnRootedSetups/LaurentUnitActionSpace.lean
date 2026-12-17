import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.SmoothCoaction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.TorsorRingLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.SmoothPullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.TwistedUnitAction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.LaurentUnitActionSpace
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.hom_to_spec_intLocalization_ext {X : Scheme.{u}} (f g : X ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) : f = g :=
  ext_to_Spec (CommRingCat.hom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.localizationInt_ringHom_ext _ _))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.laurentStructureMap (p : ℕ) [Fact p.Prime] :
    Spec (CommRingCat.of (LaurentPolynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) :=
  Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* LaurentPolynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.smooth_laurentStructureMap : Smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.laurentStructureMap.{u} p) := HasRingHomProperty.Spec_iff.mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.smooth_laurentPolynomial_C _)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.laurentUnit (p : ℕ) [Fact p.Prime] : Γ(Spec (CommRingCat.of (LaurentPolynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))), ⊤)ˣ :=
  Units.map (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))).inv.hom.toMonoidHom
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.laurentUnit_val : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.laurentUnit.{u} p : Γ(Spec (CommRingCat.of (LaurentPolynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))), ⊤)) =
    (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))).inv (LaurentPolynomial.T 1) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.unitsMap_inv {Y Z : Scheme.{u}} (h : Y ⟶ Z) (u : Γ(Z, ⊤)ˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback h u⁻¹ = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback h u)⁻¹ := map_inv _ u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.unit_action_space_exists : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.UnitActionSpaceExists.{u} p := by
  intro E Er q t hup
  have h := hup.1
  set Y := pullback Er.s (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.laurentStructureMap p)
  set pr : Y ⟶ Er.EE := pullback.fst Er.s (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.laurentStructureMap p)
  set τ : Y ⟶ _ := pullback.snd Er.s (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.laurentStructureMap p)
  set V : Γ(Y, ⊤)ˣ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.laurentUnit p)
  set act := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.unitAction h pr V
  have hc1 : act ≫ Er.s = τ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.laurentStructureMap p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.hom_to_spec_intLocalization_ext _ _
  have hc2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.unitAction h pr V⁻¹ ≫ Er.s = τ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.laurentStructureMap p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.hom_to_spec_intLocalization_ext _ _
  set sh := pullback.lift act τ hc1
  set sh' := pullback.lift (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.unitAction h pr V⁻¹) τ hc2
  have hV : ∀ k : Y ⟶ Y, k ≫ τ = τ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback k V = V := fun k hk => by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback_comp, hk]
  have e1 : sh ≫ sh' = 𝟙 Y := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.comp_unitAction, pullback.lift_fst, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.unitsMap_inv,
        hV sh (pullback.lift_snd _ _ _), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.unitAction_unitAction, inv_mul_cancel, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.unitAction_one]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
  have e2 : sh' ≫ sh = 𝟙 Y := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.comp_unitAction, pullback.lift_fst,
        hV sh' (pullback.lift_snd _ _ _), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.unitAction_unitAction, mul_inv_cancel, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.unitAction_one]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
  have : IsIso sh := ⟨⟨sh', e1, e2⟩⟩
  have hact : act = sh ≫ pr := (pullback.lift_fst _ _ _).symm
  refine ⟨Y, act, pr, V, inferInstance, inferInstance, inferInstance, ?_, V.isUnit, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.unitAction_comp_base h pr V,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.unitAction_parameter h pr V, ?_, ?_⟩
  · rw [hact]; infer_instance
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.unitAction_root, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  · intro Z f g v' hv' hq hT hw
    set Uv := hv'.unit
    set m : Z ⟶ Spec (CommRingCat.of (LaurentPolynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) :=
      Z.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSectionsHom (g ≫ Er.s)) Uv))
    have hm : g ≫ Er.s = m ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.laurentStructureMap p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.hom_to_spec_intLocalization_ext _ _
    refine ⟨pullback.lift g m hm, ?_, pullback.lift_fst _ _ _⟩
    have hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback (pullback.lift g m hm) V = Uv := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback_comp, pullback.lift_snd]
      ext
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback_val, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.laurentUnit_val, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSections_toSpecΓ_comp_spec_map]
      simp [LaurentPolynomial.eval₂_T, Uv]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.comp_unitAction, pullback.lift_fst, hU]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.rootTorsor_hom_ext h ?_ ?_ ?_
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.unitAction_comp_base, hq]
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.unitAction_parameter, hT]
      rfl
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.unitAction_root, ← hw, ← mul_assoc]
      have e : ((Uv ^ Er.r0)⁻¹ : Γ(Z, ⊤)ˣ).val * v' ^ Er.r0 = 1 := by
        have e0 : (Uv : Γ(Z, ⊤)) = v' := hv'.unit_spec
        rw [← e0, ← Units.val_pow_eq_pow_val, Units.inv_mul]
      rw [e, one_mul]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.LaurentUnitActionSpace
