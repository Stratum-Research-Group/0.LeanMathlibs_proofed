import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionDescentProperties
open CategoryTheory CategoryTheory.Limits TensorProduct

open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion

theorem fg_top_residueField {A R : Type u} [CommRing A] [CommRing R] [Algebra A R] [Algebra.FiniteType A R]
    (P : Ideal R) [P.IsPrime] [Algebra (P.comap (algebraMap A R)).ResidueField P.ResidueField]
    [IsScalarTower A (P.comap (algebraMap A R)).ResidueField P.ResidueField] :
    (⊤ : IntermediateField (P.comap (algebraMap A R)).ResidueField P.ResidueField).FG := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra A R).FG)
  refine ⟨s.image (algebraMap R P.ResidueField), ?_⟩
  rw [eq_top_iff]
  intro x _
  set L := IntermediateField.adjoin (P.comap (algebraMap A R)).ResidueField
    (↑(s.image (algebraMap R P.ResidueField)) : Set P.ResidueField)
  have hR : ∀ r : R, algebraMap R P.ResidueField r ∈ L := by
    intro r
    have hr : r ∈ Algebra.adjoin A (s : Set R) := hs ▸ Algebra.mem_top
    induction hr using Algebra.adjoin_induction with
    | mem y hy =>
      exact IntermediateField.subset_adjoin _ _ (by simp only [Finset.coe_image]; exact ⟨y, hy, rfl⟩)
    | algebraMap a =>
      rw [← IsScalarTower.algebraMap_apply A R P.ResidueField,
        IsScalarTower.algebraMap_apply A (P.comap (algebraMap A R)).ResidueField P.ResidueField]
      exact L.algebraMap_mem _
    | add y z _ _ hy hz => rw [map_add]; exact L.add_mem hy hz
    | mul y z _ _ hy hz => rw [map_mul]; exact L.mul_mem hy hz
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R ⧸ P) x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Ideal.algebraMap_quotient_residueField_mk, Ideal.algebraMap_quotient_residueField_mk]
  exact L.div_mem (hR a) (hR b)

theorem isRegular_localization_of_ringEquiv {D D' : Type u} [CommRing D] [CommRing D'] (e : D ≃+* D')
    (q : Ideal D) [q.IsPrime]
    (h : IsRegularLocalRing (Localization.AtPrime (q.comap (e.symm : D' →+* D)))) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  have H : (q.comap (e.symm : D' →+* D)).primeCompl.map (e.symm : D' ≃+* D).toMonoidHom = q.primeCompl := by
    ext z
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, Ideal.mem_comap]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      exact ⟨e z, by simpa using hz, by simp⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (q.comap (e.symm : D' →+* D)))
      (Localization.AtPrime q) e.symm H)

theorem isRegularLocalRing_fiber_of_eq {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T) (Q r : Ideal T) [Q.IsPrime]
    [r.IsPrime] (h : r = Q) (P : Ideal R) (hP : P = Q.comap f)
    (H : IsRegularLocalRing (Localization.AtPrime r ⧸ P.map ((algebraMap T (Localization.AtPrime r)).comp f))) :
    IsRegularLocalRing (Localization.AtPrime Q ⧸
      (Q.comap f).map ((algebraMap T (Localization.AtPrime Q)).comp f)) := by
  subst h
  subst hP
  exact H

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion

theorem hasRegularLocalFibersOfPushout : HasRegularLocalFibersOfPushout.{u} := by
  intro A B R T _ _ _ _ _ _ _ _ _ f β H hreg Q _
  let _ : Algebra R T := f.toAlgebra
  have hPp : (Q.comap f).IsPrime := Ideal.comap_isPrime f Q
  let Qs : PrimeSpectrum T := ⟨Q, inferInstance⟩
  have hQs : Qs ∈ PrimeSpectrum.comap (algebraMap R T) ⁻¹' {⟨Q.comap f, hPp⟩} := rfl
  let q := PrimeSpectrum.preimageEquivFiber R T ⟨Q.comap f, hPp⟩ ⟨Qs, hQs⟩
  have hq : q.asIdeal.comap (Algebra.TensorProduct.includeRight : T →ₐ[R] (Q.comap f).Fiber T) = Q :=
    congrArg (fun z => z.1.asIdeal)
      ((PrimeSpectrum.preimageEquivFiber R T ⟨Q.comap f, hPp⟩).left_inv ⟨Qs, hQs⟩)
  refine isRegularLocalRing_fiber_of_eq f Q _ hq (Q.comap f) rfl ?_
  let _ : Algebra ((Q.comap f).comap (algebraMap A R)).ResidueField (Q.comap f).ResidueField :=
    (Ideal.ResidueField.map ((Q.comap f).comap (algebraMap A R)) (Q.comap f) (algebraMap A R) rfl).toAlgebra
  have : IsScalarTower A ((Q.comap f).comap (algebraMap A R)).ResidueField (Q.comap f).ResidueField :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [RingHom.algebraMap_toAlgebra, Ideal.ResidueField.map_algebraMap,
        ← IsScalarTower.algebraMap_apply]
  have hFG := fg_top_residueField (A := A) (R := R) (Q.comap f)
  obtain ⟨-, hregQ⟩ := hreg.2 ((Q.comap f).comap (algebraMap A R)) (Q.comap f).ResidueField hFG
  have H2 := CommRingCat.isPushout_tensorProduct R (Q.comap f).ResidueField T
  have big := H.paste_horiz H2
  have H3 := (CommRingCat.isPushout_tensorProduct A B (Q.comap f).ResidueField).flip
  have hcomp : CommRingCat.ofHom (algebraMap A R) ≫ CommRingCat.ofHom (algebraMap R (Q.comap f).ResidueField) =
      CommRingCat.ofHom (algebraMap A (Q.comap f).ResidueField) := by
    ext a
    exact (IsScalarTower.algebraMap_apply A R (Q.comap f).ResidueField a).symm
  rw [hcomp] at big
  let eR := (IsPushout.isoIsPushout _ _ big H3).commRingCatIsoToRingEquiv
  have hq' : IsRegularLocalRing (Localization.AtPrime q.asIdeal) :=
    isRegular_localization_of_ringEquiv eR q.asIdeal (hregQ _)
  have := IsRegularLocalRing.of_ringEquiv (Ideal.Fiber.algEquivAux₂ (Q.comap f) q.asIdeal).toRingEquiv
  rw [Ideal.map_map] at this
  exact this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
