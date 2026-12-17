import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.GRingsOfFiniteType
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.BaseChangeFiber
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.RegularAlgebraInvariance
open IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

namespace SubsingletonRegularity

theorem isNoetherianRing_and_isRegularLocalRing_of_subsingleton (T : Type u) [CommRing T] [Subsingleton T] :
    IsNoetherianRing T ∧ ∀ (Q : Ideal T) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q) := by
  refine ⟨inferInstance, fun Q hQ => ?_⟩
  exact absurd (Subsingleton.elim Q ⊤) hQ.ne_top

end SubsingletonRegularity

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange.SubsingletonRegularity in
theorem isRegularAlgOfLocalization : IsRegularAlgOfLocalization.{u} := by
  intro A R C _ _ _ _ _ _ _ M _ hRC
  refine ⟨?_, ?_⟩
  · haveI := hRC.1
    haveI : Module.Flat A R := IsLocalization.flat R M
    exact Module.Flat.trans A R C
  · intro P hP K _ _ _ _ hK
    by_cases hd : Disjoint (M : Set A) (P : Set A)
    · let P' : Ideal R := P.map (algebraMap A R)
      haveI hP' : P'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M R P hP hd
      have hc : P = P'.comap (algebraMap A R) :=
        (IsLocalization.under_map_of_isPrime_disjoint M R hP hd).symm
      let φ := Ideal.ResidueField.map P P' (algebraMap A R) hc
      have hbij : Function.Bijective φ :=
        (RingHom.surjectiveOnStalks_of_isLocalization (M := M) R).residueFieldMap_bijective P P' hc
      let e : P.ResidueField ≃+* P'.ResidueField := RingEquiv.ofBijective φ hbij
      have he : ∀ a : A, e.symm (algebraMap R P'.ResidueField (algebraMap A R a)) =
          algebraMap A P.ResidueField a := by
        intro a
        rw [RingEquiv.symm_apply_eq]
        exact (Ideal.ResidueField.map_algebraMap P P' (algebraMap A R) hc a).symm
      have hu : ∀ m : M, IsUnit (algebraMap A K m) := by
        intro m
        rw [isUnit_iff_ne_zero, IsScalarTower.algebraMap_apply A P.ResidueField K]
        intro h0
        rw [map_eq_zero_iff _ (algebraMap P.ResidueField K).injective,
          Ideal.algebraMap_residueField_eq_zero] at h0
        exact Set.disjoint_left.mp hd m.2 h0
      letI iRK : Algebra R K := (IsLocalization.lift (M := M) (S := R) hu).toAlgebra
      haveI : IsScalarTower A R K := IsScalarTower.of_algebraMap_eq (fun a =>
        (IsLocalization.lift_eq (M := M) (S := R) hu a).symm)
      letI iPK : Algebra P'.ResidueField K :=
        ((algebraMap P.ResidueField K).comp e.symm.toRingHom).toAlgebra
      have hRK : algebraMap R K =
          ((algebraMap P.ResidueField K).comp e.symm.toRingHom).comp (algebraMap R P'.ResidueField) := by
        refine IsLocalization.ringHom_ext M ?_
        ext a
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
        rw [← IsScalarTower.algebraMap_apply A R K, he a, ← IsScalarTower.algebraMap_apply]
      haveI : IsScalarTower R P'.ResidueField K := IsScalarTower.of_algebraMap_eq (fun r => by
        rw [hRK]; rfl)
      have hr : Set.range (algebraMap P'.ResidueField K) = Set.range (algebraMap P.ResidueField K) := by
        show Set.range ((algebraMap P.ResidueField K).comp e.symm.toRingHom) = _
        rw [RingHom.coe_comp]
        exact e.symm.surjective.range_comp _
      obtain ⟨hn, hreg⟩ := hRC.2 P' K (ExistsBlowupRegularAtCharZeroPoints.intermediateField_fg_top_of_range_eq hr hK)
      let f : C ⊗[R] K ≃+* C ⊗[A] K := (IsLocalization.algebraTensorEquiv M R C K).toRingEquiv
      haveI := hn
      exact ⟨isNoetherianRing_of_ringEquiv _ f, fun Q _ => QuasiExcellentResolution.QuasiExcellentComparison.isRegularLocalRing_localization_of_ringEquiv f hreg Q⟩
    · obtain ⟨m, hmM, hmP⟩ := Set.not_disjoint_iff.mp hd
      have hK0 : algebraMap A K m = 0 := by
        rw [IsScalarTower.algebraMap_apply A P.ResidueField K,
          (Ideal.algebraMap_residueField_eq_zero).mpr hmP, map_zero]
      have hCu : IsUnit (algebraMap A C m) := by
        rw [IsScalarTower.algebraMap_apply A R C]
        exact (IsLocalization.map_units R (⟨m, hmM⟩ : M)).map _
      have h1 : IsUnit (Algebra.TensorProduct.includeLeft (R := A) (S := A) (B := K)
          (algebraMap A C m)) := hCu.map _
      have h2 : Algebra.TensorProduct.includeLeft (R := A) (S := A) (B := K) (algebraMap A C m) = 0 := by
        rw [AlgHom.commutes, ← Algebra.TensorProduct.includeRight.commutes, hK0, map_zero]
      rw [h2, isUnit_zero_iff] at h1
      haveI : Subsingleton (C ⊗[A] K) := subsingleton_of_zero_eq_one h1
      exact isNoetherianRing_and_isRegularLocalRing_of_subsingleton _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange
