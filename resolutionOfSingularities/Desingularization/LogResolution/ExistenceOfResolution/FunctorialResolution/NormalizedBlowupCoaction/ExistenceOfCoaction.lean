import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.HomogeneousIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.AffinePreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.CoactionOnBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.FinitenessOfSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.GluingCoactionData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.IntegralBirationalExtension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.SectionsOverSpec
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.StandardWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.UniquenessOfCoaction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.ExistenceOfCoaction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnBase_kernel {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ E.EE} {t} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOf E Er q t)
    {Nu : Scheme.{u}} {ν : Nu ⟶ Er.I.subscheme} (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν ⊤) (U : E.EE.affineOpens)
    (ρA : Γ(Er.EE, q ⁻¹ᵁ U.1) →+* LaurentPolynomial Γ(Er.EE, q ⁻¹ᵁ U.1))
    (hρ : ∀ g, ρA (q.app U.1 g) = AddMonoidAlgebra.single 0 (q.app U.1 g)) :
    ∀ a, (ν ≫ Er.I.subschemeι).app _ a = 0 → ∀ l, (ν ≫ Er.I.subschemeι).app _ ((ρA a).coeff l) = 0 := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.isAffineHom_of_isUpOf h
  have hA : IsAffineOpen (q ⁻¹ᵁ U.1) := U.2.preimage q
  let V : Er.EE.affineOpens := ⟨q ⁻¹ᵁ U.1, hA⟩
  have hk : ∀ a, (ν ≫ Er.I.subschemeι).app (q ⁻¹ᵁ U.1) a = 0 ↔ a ∈ Er.I.ideal V := by
    intro a
    rw [← Er.I.ker_subschemeι_app V, RingHom.mem_ker]
    have e := ConcreteCategory.congr_hom (Scheme.Hom.comp_app ν Er.I.subschemeι (q ⁻¹ᵁ U.1)) a
    constructor
    · intro h0
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_injective_of_isNormalizedBlowup Er hN
      rw [map_zero]
      exact e.symm.trans h0
    · intro h0
      refine e.trans ?_
      erw [CommRingCat.comp_apply, h0, map_zero]
  have hmap : Er.I.ideal V = Ideal.map (q.app U.1).hom (E.I.ideal U) := by
    rw [h.2.2.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.comap_ideal_on_affine E.EE Er.EE q E.I U V le_rfl, ← Scheme.Hom.app_eq_appLE]
  set J := Ideal.map (q.app U.1).hom (E.I.ideal U) with hJ
  have key : ∀ z ∈ J, AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk J) (ρA z) = 0 := by
    intro z hz
    refine Submodule.span_induction (p := fun z _ => AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk J) (ρA z) = 0)
      ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨g, hg, rfl⟩
      rw [hρ, AddMonoidAlgebra.mapRingHom_single,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hg), AddMonoidAlgebra.single_zero]
    · simp
    · intro x y _ _ hx hy
      rw [map_add, map_add, hx, hy, add_zero]
    · intro r x _ hx
      rw [smul_eq_mul, map_mul, map_mul, hx, mul_zero]
  intro a ha l
  rw [hk, hmap] at ha ⊢
  have := congrArg (fun y : LaurentPolynomial (Γ(Er.EE, q ⁻¹ᵁ U.1) ⧸ J) => y.coeff l) (key a ha)
  simp only [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
    Pi.zero_apply] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mp this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_coaction_hasStandardWeights {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ E.EE} {t} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOf E Er q t)
    {Nu : Scheme.{u}} {ν : Nu ⟶ Er.I.subscheme} (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν ⊤) (U : E.EE.affineOpens) :
    ∃ ρ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.HasStandardWeights Er (ν ≫ Er.I.subschemeι) q U ((ν ≫ Er.I.subschemeι) ⁻¹ᵁ (q ⁻¹ᵁ U.1)) le_rfl ρ := by
  obtain ⟨ρA, h0, h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_coaction_on_base h U
  obtain ⟨-, hW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.preimage_isAffineOpen h hN U
  have hτ : (ν ≫ Er.I.subschemeι).app _ (Er.EE.presheaf.map (homOfLE le_top).op Er.T') =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er (ν ≫ Er.I.subschemeι) ((ν ≫ Er.I.subschemeι) ⁻¹ᵁ (q ⁻¹ᵁ U.1)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_eq_tSection _
  have hw : (ν ≫ Er.I.subschemeι).app _ (Er.EE.presheaf.map (homOfLE le_top).op Er.w) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.wSection Er (ν ≫ Er.I.subschemeι) ((ν ≫ Er.I.subschemeι) ⁻¹ᵁ (q ⁻¹ᵁ U.1)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_eq_wSection _
  have hnz := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection_nonZeroDivisor Er hN ((ν ≫ Er.I.subschemeι) ⁻¹ᵁ (q ⁻¹ᵁ U.1))
  rw [← hτ] at hnz
  obtain ⟨ρB, hρB⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coaction_extends_of_integral_birational ((ν ≫ Er.I.subschemeι).app (q ⁻¹ᵁ U.1)).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_isIntegral h hN U)
    (Er.EE.presheaf.map (homOfLE le_top).op Er.T') hnz
    (fun b => by
      obtain ⟨n, a, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_tSection_pow_mul_eq_app h hN U b
      refine ⟨n, a, ?_⟩
      rw [← hτ] at e
      exact e)
    (fun x hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.mem_range_of_isIntegral_away hN hW _ hnz x hx) ρA h1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnBase_kernel h hN U ρA h0)
  have hB : ∀ a, ρB ((ν ≫ Er.I.subschemeι).app _ a) =
      AddMonoidAlgebra.mapRingHom ℤ ((ν ≫ Er.I.subschemeι).app (q ⁻¹ᵁ U.1)).hom (ρA a) := fun a =>
    congrArg (fun φ => φ a) hρB
  refine ⟨ρB, fun g => ?_, ?_, ?_⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection_preimage, hB, h0, AddMonoidAlgebra.mapRingHom_single]
  · rw [← hτ, hB, h1, AddMonoidAlgebra.mapRingHom_single]
  · rw [← hw, hB, h2, AddMonoidAlgebra.mapRingHom_single]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.normalizedBlowupCoactionExists : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.NormalizationCarriesCoaction.{u} p := by
  intro E Er q t _ hUp Nu ν hN
  have h := hUp.1
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_coactionDatum_of_local ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.preimage_isAffineOpen h hN, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.inf_isAffineOpen E, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection_nonZeroDivisor Er hN, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.ringHom_ext_of_pullback h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_tSection_pow_mul_eq_app h hN, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_coaction_hasStandardWeights h hN⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.ExistenceOfCoaction
