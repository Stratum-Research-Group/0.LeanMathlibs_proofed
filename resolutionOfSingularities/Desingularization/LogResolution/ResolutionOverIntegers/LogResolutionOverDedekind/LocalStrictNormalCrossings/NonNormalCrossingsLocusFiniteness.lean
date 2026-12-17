import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.RegularLocalizationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.NormalCrossingsBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjIsProper
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.QuasiProjectiveModification
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsLocusOpen

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus

theorem isOpen_setOf_isStrictNormalCrossingsDivisorAt (R : Type u) [CommRing R] [IsNoetherianRing R] (hJ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HasOpenRegularLocusOfFiniteType R)
    {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType s] (D : X.IdealSheafData) :
    IsOpen {x : X | IsStrictNormalCrossingsDivisorAt D x} := by
  classical
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨hreg, U, hxU, n, f, J, hrsop, hD⟩ := hx
  let φ : R →+* Γ(X, U.1) :=
    (s.appLE ⊤ U.1 (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
  letI : Algebra R Γ(X, U.1) := φ.toAlgebra
  have hA : Algebra.FiniteType R Γ(X, U.1) := by
    have H := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) s inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨U.1, U.2⟩ (by simp)
    have H2 : φ.FiniteType := RingHom.FiniteType.comp H (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).2)
    exact H2
  set P := (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal
  have hregP := (isRegularLocalRing_stalk_iff U.2 x hxU).mp hreg
  have hind := linearIndependentCotangent_of_isRegularParameterSystem _ hrsop
  have key : ∀ T : Finset (Fin n), ∃ sT ∉ P, ∀ (p' : Ideal Γ(X, U.1)) [p'.IsPrime], sT ∉ p' →
      (∀ j : Fin T.card, f (T.equivFin.symm j) ∈ p') →
      IsRegularLocalRing (Localization.AtPrime p') ∧
        LinearIndependentCotangent (fun j => algebraMap _ (Localization.AtPrime p') (f (T.equivFin.symm j))) := by
    intro T
    apply exists_nhd_isRegularLocalRing_linearIndependentCotangent R hJ _ P hregP
    have h1 := linearIndependentCotangent_comp_injective _ hind (fun j => (T.equivFin.symm j : Fin n))
      (Subtype.val_injective.comp (Equiv.injective _))
    exact (linearIndependentCotangent_germ_iff U.2 x hxU _).mp h1
  choose sT hsT hsT' using key
  set S : Γ(X, U.1) := ∏ T ∈ J.powerset, sT T
  have hSP : S ∈ P.primeCompl := prod_mem fun T _ => hsT T
  refine ⟨X.basicOpen S, fun y hyS => ?_, (X.basicOpen S).isOpen,
    (Scheme.mem_basicOpen _ _ _ hxU).mpr ((isUnit_germ_iff_notMem_primeIdealOf U.2 x hxU S).mpr hSP)⟩
  have hyU : y ∈ U.1 := X.basicOpen_le S hyS
  have hSy : S ∉ (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal :=
    (isUnit_germ_iff_notMem_primeIdealOf U.2 y hyU S).mp ((Scheme.mem_basicOpen _ _ _ hyU).mp hyS)
  set T := J.filter (fun i => f i ∈ (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal)
  have hTmem : T ∈ J.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hsTy : sT T ∉ (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal := fun h => hSy (by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem sT hTmem
    rw [show S = sT T * k from hk]
    exact Ideal.mul_mem_right _ _ h)
  have hf : ∀ j : Fin T.card, f (T.equivFin.symm j) ∈ (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal :=
    fun j => (Finset.mem_filter.mp (T.equivFin.symm j).2).2
  obtain ⟨hr, hi⟩ := hsT' T _ hsTy hf
  exact isStrictNormalCrossingsDivisorAt_of_germ D U f J hD y hyU T (Finset.filter_subset _ _)
    (fun i hi hni h => hni (Finset.mem_filter.mpr ⟨hi, h⟩))
    ((isRegularLocalRing_stalk_iff U.2 y hyU).mpr hr) ((linearIndependentCotangent_germ_iff U.2 y hyU _).mpr hi)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsLocusOpen
