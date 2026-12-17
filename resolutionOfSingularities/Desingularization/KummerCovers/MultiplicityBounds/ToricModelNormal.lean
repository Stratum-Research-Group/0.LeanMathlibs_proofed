import Desingularization.KummerCovers.MultiplicityBounds.ToricHyperplaneMonomial
import Desingularization.KummerCovers.MultiplicityBounds.NormalityOfEtale

open AlgebraicGeometry CategoryTheory

universe u
namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

theorem isDomain_and_isIntegrallyClosed_of_ringEquiv {S S' : Type u} [CommRing S] [CommRing S'] (e : S ≃+* S')
    (h : IsDomain S' ∧ IsIntegrallyClosed S') : IsDomain S ∧ IsIntegrallyClosed S := by
  obtain ⟨h1, h2⟩ := h
  have : IsDomain S := Function.Injective.isDomain e.toRingHom e.injective
  exact ⟨this, IsIntegrallyClosed.of_equiv e.symm⟩

theorem stalk_normal_of_etale {T : Type u} [CommRing T] [IsDomain T] [IsIntegrallyClosed T] {U : Scheme.{u}}
    (h : U ⟶ Spec (CommRingCat.of T)) [Etale h] (x : U) :
    IsDomain (U.presheaf.stalk x) ∧ IsIntegrallyClosed (U.presheaf.stalk x) := by
  have key : ∀ (R : CommRingCat.{u}) (φ : Spec R ⟶ Spec (CommRingCat.of T)) (y : Spec R), Etale φ →
      IsDomain ((Spec R).presheaf.stalk y) ∧ IsIntegrallyClosed ((Spec R).presheaf.stalk y) := by
    intro R φ y hφ
    rw [← Spec.map_preimage φ] at hφ
    have h1 : (Spec.preimage φ).hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).1 hφ
    let := (Spec.preimage φ).hom.toAlgebra
    have : Algebra.Etale T R := h1
    have : y.asIdeal.IsPrime := y.isPrime
    exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isDomain_and_isIntegrallyClosed_of_ringEquiv (Spec.stalkIso R y).commRingCatIsoToRingEquiv
      (etale_localization_normal (A := T) (C := R) y.asIdeal (Localization.AtPrime y.asIdeal))
  obtain ⟨i, y, rfl⟩ := U.affineCover.exists_eq x
  have : IsOpenImmersion (U.affineCover.f i) := inferInstance
  have : Etale (U.affineCover.f i) := HasRingHomProperty.of_isOpenImmersion RingHom.Etale.containsIdentities
  have hφ : Etale (U.affineCover.f i ≫ h) := Etale.etale_comp _ _
  exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isDomain_and_isIntegrallyClosed_of_ringEquiv (asIso ((U.affineCover.f i).stalkMap y)).commRingCatIsoToRingEquiv
    (key _ (U.affineCover.f i ≫ h) y hφ)

theorem isNormal_of_isToric : NormalOfLocallyToric.{u} := by
  intro O' _ _ _ V g hT v
  obtain ⟨U, n, k, s, nr, q₀, hq, ϖ, h, hv, hsh, hirr, het, -⟩ := hT v
  have : Etale h := het
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exfalso
    subst hk
    have hq0 : q₀ = 0 := hsh q₀ (fun i => i.elim0)
    subst hq0
    have hu : IsUnit (1 - ϖ) := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits ϖ hirr.not_isUnit
    have hI : Ideal.span {(AddMonoidAlgebra.single (⟨0, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ : monomialCone nr) (1 : O') -
        algebraMap O' (AddMonoidAlgebra O' (monomialCone nr)) ϖ)} = ⊤ := by
      rw [Ideal.span_singleton_eq_top]
      have h1 : AddMonoidAlgebra.single (⟨0, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ : monomialCone nr) (1 : O') =
          algebraMap O' (AddMonoidAlgebra O' (monomialCone nr)) 1 := by
        rw [map_one, AddMonoidAlgebra.one_def]; rfl
      rw [h1, ← map_sub]
      exact hu.map _
    have hR : Subsingleton (AddMonoidAlgebra O' (monomialCone nr) ⧸ Ideal.span {(AddMonoidAlgebra.single
        (⟨0, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ : monomialCone nr) (1 : O') - algebraMap O' (AddMonoidAlgebra O' (monomialCone nr)) ϖ)}) :=
      Ideal.Quotient.subsingleton_iff.2 hI
    have h01 : (0 : ToricModel O' (monomialCone nr) ⟨0, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ) = 1 := by
      rw [← map_one MvPolynomial.C, ← map_zero MvPolynomial.C]
      exact congrArg _ (Subsingleton.elim _ _)
    have : Subsingleton (ToricModel O' (monomialCone nr) ⟨0, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ) := subsingleton_of_zero_eq_one h01
    exact (h ⟨v, hv⟩).isPrime.ne_top (Subsingleton.elim _ _)
  · obtain ⟨hd, hn⟩ := toricModel_normal nr hq hirr ⟨0, hk⟩ s
    exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isDomain_and_isIntegrallyClosed_of_ringEquiv (U.stalkIso ⟨v, hv⟩).commRingCatIsoToRingEquiv.symm
      (stalk_normal_of_etale h ⟨v, hv⟩)

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
