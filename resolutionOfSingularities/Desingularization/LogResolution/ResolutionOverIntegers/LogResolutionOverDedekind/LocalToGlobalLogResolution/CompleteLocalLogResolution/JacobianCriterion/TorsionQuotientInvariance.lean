import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.IdealSheafSpanSingleton
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup
universe u

namespace Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution

variable {R R' : Type u} [CommRing R] [CommRing R']

theorem map_sectionsRingHom {T : Scheme.{u}} (g : T ⟶ Spec (CommRingCat.of R)) {U V : T.Opens} (h : U ≤ V) (r : R) :
    T.presheaf.map (homOfLE h).op (sectionsRingHom g V r) = sectionsRingHom g U r := by
  show (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appLE ⊤ V le_top) ≫ T.presheaf.map (homOfLE h).op) r = _
  rw [Category.assoc]; erw [Scheme.Hom.appLE_map]; rfl

theorem toSpecΓ_comp_sectionsRingHom_top {T : Scheme.{u}} (g : T ⟶ Spec (CommRingCat.of R)) :
    T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (sectionsRingHom g ⊤)) = g := by
  have h1 : CommRingCat.ofHom (sectionsRingHom g ⊤) = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop := by
    rw [LocalResolutionPropertyOfCompletion.appTop_eq_appLE]; rfl
  rw [h1, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

theorem exists_lift_of_isLocallyGeneratedByNonZeroDivisor (φ : R →+* R') (π : R) (N : ℕ) (hs : Function.Surjective φ) (hk : ∀ x, φ x = 0 → π ^ N * x = 0)
    {T : Scheme.{u}} (g : T ⟶ Spec (CommRingCat.of R)) {I : T.IdealSheafData} (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I)
    (h : g.base ⁻¹' zeroLocus π ⊆ I.support) : ∃ g' : T ⟶ Spec (CommRingCat.of R'), g' ≫ Spec.map (CommRingCat.ofHom φ) = g := by
  have hz : ∀ x, φ x = 0 → sectionsRingHom g ⊤ x = 0 := by
    intro x hx
    refine Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.eq_zero_of_germ_eq_zero _ _ fun y hy => ?_
    obtain ⟨U, hyU, hU⟩ := exists_sectionsRingHom_mem_nonZeroDivisors g π hI h y
    have h0 : sectionsRingHom g U.1 x = 0 := by
      have := congrArg (sectionsRingHom g U.1) (hk x hx)
      rw [map_mul, map_pow, map_zero, mul_comm] at this
      exact mem_nonZeroDivisors_iff_right.mp (pow_mem hU N) _ this
    rw [← TopCat.Presheaf.germ_res_apply T.presheaf (homOfLE (le_top : U.1 ≤ ⊤)) y hyU, map_sectionsRingHom, h0, map_zero]
  let ψ : R' →+* Γ(T, ⊤) := RingHom.liftOfSurjective φ hs ⟨sectionsRingHom g ⊤, fun x hx => hz x hx⟩
  have hψ : ψ.comp φ = sectionsRingHom g ⊤ := RingHom.liftOfRightInverse_comp _ _ _ _
  refine ⟨T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ), ?_⟩
  rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ, toSpecΓ_comp_sectionsRingHom_top]

theorem support_comap {X Y : Scheme.{u}} (J : Y.IdealSheafData) (g : X ⟶ Y) :
    ((J.comap g).support : Set X) = g.base ⁻¹' (J.support : Set Y) := by
  rw [Scheme.IdealSheafData.support_comap]; rfl

theorem isReduced_of_isRegularLocalRing_stalk_off_support {T : Scheme.{u}} {I : T.IdealSheafData} (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I)
    (h : ∀ y : T, y ∉ I.support → IsRegularLocalRing (T.presheaf.stalk y)) : IsReduced T := by
  have hst : ∀ x : T, _root_.IsReduced (T.presheaf.stalk x) := by
    intro x
    obtain ⟨U, t, hx, ht, hU⟩ := hI x
    have hred : _root_.IsReduced Γ(T, U.1) := by
      refine ⟨fun s hs => ?_⟩
      have inst := U.2.isLocalization_basicOpen t
      have hg0 : algebraMap Γ(T, U.1) Γ(T, T.basicOpen t) s = 0 := by
        refine Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.eq_zero_of_germ_eq_zero _ _ fun y hy => ?_
        have hyU : y ∈ U.1 := T.basicOpen_le t hy
        show T.presheaf.germ _ y hy (T.presheaf.map (homOfLE (T.basicOpen_le t)).op s) = 0
        rw [TopCat.Presheaf.germ_res_apply]
        have hys : y ∉ I.support := by
          rw [Scheme.IdealSheafData.mem_support_iff_of_mem hyU, hU]
          simp only [Scheme.mem_zeroLocus_iff, not_forall, not_not]
          exact ⟨t, Ideal.subset_span rfl, hy⟩
        have := h y hys
        have : IsDomain (T.presheaf.stalk y) := inferInstance
        exact (hs.map (T.presheaf.germ U.1 y hyU).hom).eq_zero
      obtain ⟨⟨m, k, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers t) _ s).1 hg0
      exact mem_nonZeroDivisors_iff_right.mp (pow_mem ht k) s (by rw [mul_comm]; exact hm)
    have hloc := U.2.isLocalization_stalk ⟨x, hx⟩
    let _ := TopCat.Presheaf.algebra_section_stalk T.presheaf (⟨x, hx⟩ : U.1)
    exact isReduced_localizationPreserves (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl _ hred
  exact isReduced_of_isReduced_stalk T

end Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution
