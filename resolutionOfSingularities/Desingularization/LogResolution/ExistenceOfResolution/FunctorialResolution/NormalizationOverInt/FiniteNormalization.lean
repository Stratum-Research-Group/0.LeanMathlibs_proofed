import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.FiniteModulesOfFractions
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationFiniteness.NormalizationFiniteness
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.StalkIsomorphism
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.FiniteNormalization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

variable {Y Y' : Scheme.{u}} (ν : Y' ⟶ Y)

variable {Y Y' : Scheme.{u}} (ν : Y' ⟶ Y)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.finite_app_of_birational_integral_of_finiteType_int [IsIntegral Y] [IsIntegral Y'] [IsIntegralHom ν]
    (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.IsBirational ν) (g : Y ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) (hg : LocallyOfFiniteType g) {W : Y.Opens} (hW : IsAffineOpen W)
    (hne : (W : Set Y).Nonempty) : (ν.app W).hom.Finite := by
  classical
  haveI : Nonempty W := ⟨⟨_, hne.some_mem⟩⟩
  obtain ⟨z, hzW, hiso⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.exists_isIso_stalkMap_of_mem ν hB W hne
  have hz : z ∈ ν ⁻¹ᵁ W := hzW
  haveI : Nonempty (ν ⁻¹ᵁ W) := ⟨⟨z, hz⟩⟩
  let φ0 : ULift.{u} ℤ →+* Γ(Y, W) :=
    (g.appLE ⊤ W le_top).hom.comp (Scheme.ΓSpecIso _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}).inv.hom
  have hft : φ0.FiniteType := by
    have h1 := g.finiteType_appLE (isAffineOpen_top _) hW (le_top)
    exact h1.comp (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}).inv).2)
  letI : Algebra (ULift.{u} ℤ) Γ(Y, W) := φ0.toAlgebra
  haveI : Algebra.FiniteType (ULift.{u} ℤ) Γ(Y, W) := hft
  letI : Algebra Γ(Y, W) Γ(Y', ν ⁻¹ᵁ W) := (ν.app W).hom.toAlgebra
  haveI : Algebra.IsIntegral Γ(Y, W) Γ(Y', ν ⁻¹ᵁ W) := ⟨fun b => ν.isIntegral_app W hW b⟩
  have hgz : Function.Injective (Y'.presheaf.germ (ν ⁻¹ᵁ W) z hz) :=
    germ_injective_of_isIntegral Y' z hz
  have hgy : Function.Injective (Y.presheaf.germ W (ν z) hzW) :=
    germ_injective_of_isIntegral Y _ hzW
  have hsm : Function.Bijective (ν.stalkMap z) := ConcreteCategory.bijective_of_isIso _
  have key : ∀ a : Γ(Y, W), Y'.presheaf.germ (ν ⁻¹ᵁ W) z hz (ν.app W a) =
      ν.stalkMap z (Y.presheaf.germ W (ν z) hzW a) := fun a =>
    (Scheme.Hom.germ_stalkMap_apply ν W z hzW a).symm
  have hAB : Function.Injective (ν.app W) := by
    intro a b h
    apply hgy
    apply hsm.1
    rw [← key, ← key, h]
  letI := Y.presheaf.algebra_section_stalk ⟨ν z, hzW⟩
  have hloc := hW.isLocalization_stalk ⟨ν z, hzW⟩
  have hfr : ∀ b : Γ(Y', ν ⁻¹ᵁ W), ∃ a a' : Γ(Y, W),
      algebraMap Γ(Y, W) Γ(Y', ν ⁻¹ᵁ W) a' ≠ 0 ∧
      algebraMap Γ(Y, W) Γ(Y', ν ⁻¹ᵁ W) a' * b = algebraMap Γ(Y, W) Γ(Y', ν ⁻¹ᵁ W) a := by
    intro b
    obtain ⟨t, ht⟩ := hsm.2 (Y'.presheaf.germ (ν ⁻¹ᵁ W) z hz b)
    obtain ⟨⟨a, a'⟩, hta⟩ := IsLocalization.mk'_surjective
      (hW.primeIdealOf ⟨ν z, hzW⟩).asIdeal.primeCompl t
    have hspec := IsLocalization.mk'_spec (Y.presheaf.stalk (ν z)) a a'
    have hta' : IsLocalization.mk' (Y.presheaf.stalk (ν z)) a a' = t := hta
    rw [hta'] at hspec
    have hu : IsUnit (algebraMap Γ(Y, W) (Y.presheaf.stalk (ν z)) a') :=
      IsLocalization.map_units _ a'
    have e1 : Y.presheaf.germ W (ν z) hzW a' * t = Y.presheaf.germ W (ν z) hzW a := by
      rw [mul_comm]
      exact hspec
    refine ⟨a, a', ?_, ?_⟩
    · intro h0
      have hu' := hu.map (ν.stalkMap z).hom
      have h2 : Y'.presheaf.germ (ν ⁻¹ᵁ W) z hz (ν.app W a') = 0 := by
        rw [show (ν.app W) a' = 0 from h0, map_zero]
      rw [key] at h2
      exact hu'.ne_zero h2
    · show (ν.app W) a' * b = (ν.app W) a
      apply hgz
      calc Y'.presheaf.germ (ν ⁻¹ᵁ W) z hz ((ν.app W) a' * b)
          = Y'.presheaf.germ (ν ⁻¹ᵁ W) z hz ((ν.app W) a') *
              Y'.presheaf.germ (ν ⁻¹ᵁ W) z hz b := map_mul _ _ _
        _ = ν.stalkMap z (Y.presheaf.germ W (ν z) hzW a') * ν.stalkMap z t := by rw [key, ht]
        _ = ν.stalkMap z (Y.presheaf.germ W (ν z) hzW a) := by rw [← map_mul, e1]
        _ = Y'.presheaf.germ (ν ⁻¹ᵁ W) z hz ((ν.app W) a) := (key a).symm
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.module_finite_of_fractions_of_finiteType_all hAB hfr

set_option backward.isDefEq.respectTransparency.types false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.isFinite_of_birational_integral_of_finiteType_int [IsIntegral Y] [IsIntegral Y'] [IsIntegralHom ν]
    (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.IsBirational ν) (g : Y ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) (hg : LocallyOfFiniteType g) : IsFinite ν := by
  let ι := {U : Y.affineOpens // ((U : Y.Opens) : Set Y).Nonempty}
  have hU : ⨆ i : ι, (i.1 : Y.Opens) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ ⨆ i : Y.affineOpens, (i : Y.Opens) := by
      rw [iSup_affineOpens_eq_top]
      trivial
    obtain ⟨U, hxU⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨U, x, hxU⟩, hxU⟩
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsFinite) (fun i : ι => (i.1 : Y.Opens))
    hU (fun i => ?_)
  haveI : IsAffine (i.1 : Y.Opens) := i.1.2
  refine (HasAffineProperty.iff_of_isAffine (P := @IsFinite)).2 ⟨?_, ?_⟩
  · exact i.1.2.preimage ν
  · rw [morphismRestrict_appTop]
    have hE : (i.1 : Y.Opens).ι ''ᵁ ⊤ = i.1 := by simp
    have hW' : IsAffineOpen ((i.1 : Y.Opens).ι ''ᵁ ⊤) := by
      rw [hE]
      exact i.1.2
    have hne : (((i.1 : Y.Opens).ι ''ᵁ ⊤ : Y.Opens) : Set Y).Nonempty := by
      rw [hE]
      exact i.2
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.finite_app_of_birational_integral_of_finiteType_int ν hB g hg hW' hne
    exact RingHom.Finite.comp
      (RingHom.Finite.of_surjective _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.surjective_presheaf_map_eqToHom Y' _)) h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.isFinite_normalization_of_finiteType_int {Y Y' : Scheme.{u}} [IsIntegral Y] (g : Y ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) (hg : LocallyOfFiniteType g)
    (ν : Y' ⟶ Y) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.IsNormalization ν) : IsFinite ν := by
  obtain ⟨hY'i, -, hνi, hνb⟩ := hN
  haveI := hY'i
  haveI := hνi
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.isFinite_of_birational_integral_of_finiteType_int ν hνb g hg

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.FiniteNormalization
