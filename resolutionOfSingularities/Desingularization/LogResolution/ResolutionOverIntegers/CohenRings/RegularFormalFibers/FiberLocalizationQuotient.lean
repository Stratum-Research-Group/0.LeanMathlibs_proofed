import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FormalFiberRegularityProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionNoetherianComplete
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
namespace FormalFiber

theorem eq_bot_or_maximalIdeal_le {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (q : Ideal O) [q.IsPrime] :
    q = ⊥ ∨ maximalIdeal O ≤ q := by
  by_cases h : q = ⊥
  · exact Or.inl h
  · right
    have : q.IsMaximal := IsPrime.to_maximal_ideal h
    exact le_of_eq (IsLocalRing.eq_maximalIdeal this).symm

theorem charZero_residueField_of_comap_eq_bot {O A : Type u} [CommRing O] [CharZero O] [CommRing A] (f : O →+* A) (Q : Ideal A)
    [Q.IsPrime] (h : Q.comap f = ⊥) : CharZero Q.ResidueField := by
  apply charZero_of_injective_ringHom (f := (algebraMap A Q.ResidueField).comp f)
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [RingHom.comp_apply, Ideal.algebraMap_residueField_eq_zero] at hx
  have hx' : x ∈ Q.comap f := hx
  rw [h] at hx'
  exact hx'

theorem isGeometricallyRegularFiber_of_eq {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {P P' : Ideal A} [P.IsPrime]
    [P'.IsPrime] (h : P = P') (hg : IsGeometricallyRegularFiber A B P) : IsGeometricallyRegularFiber A B P' := by
  subst h
  exact hg

section
variable {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) (hg : Function.Surjective g) (P : Ideal S) [P.IsPrime]

theorem map_algebraMapSubmonoid_primeCompl_eq :
    Submonoid.map (RingHom.quotientKerEquivOfSurjective hg)
      (Algebra.algebraMapSubmonoid (R ⧸ RingHom.ker g) (P.comap g).primeCompl) = P.primeCompl := by
  ext y
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact hr
  · intro hy
    obtain ⟨r, rfl⟩ := hg y
    exact ⟨_, ⟨r, hy, rfl⟩, rfl⟩

noncomputable def localizationQuotientKerEquiv :
    Localization.AtPrime (P.comap g) ⧸ (RingHom.ker g).map (algebraMap R (Localization.AtPrime (P.comap g))) ≃+*
      Localization.AtPrime P :=
  IsLocalization.ringEquivOfRingEquiv (M := Algebra.algebraMapSubmonoid (R ⧸ RingHom.ker g) (P.comap g).primeCompl)
    (T := P.primeCompl) _ _ (RingHom.quotientKerEquivOfSurjective hg) (map_algebraMapSubmonoid_primeCompl_eq g hg P)

theorem localizationQuotientKerEquiv_mk (r : R) :
    localizationQuotientKerEquiv g hg P (Ideal.Quotient.mk _ (algebraMap R (Localization.AtPrime (P.comap g)) r)) =
      algebraMap S (Localization.AtPrime P) (g r) := by
  have key := IsLocalization.ringEquivOfRingEquiv_eq
    (M := Algebra.algebraMapSubmonoid (R ⧸ RingHom.ker g) (P.comap g).primeCompl)
    (T := P.primeCompl) (S := Localization.AtPrime (P.comap g) ⧸ (RingHom.ker g).map (algebraMap R (Localization.AtPrime (P.comap g))))
    (Q := Localization.AtPrime P) (j := RingHom.quotientKerEquivOfSurjective hg) (map_algebraMapSubmonoid_primeCompl_eq g hg P)
    (Ideal.Quotient.mk _ r)
  exact key

end

end FormalFiber
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
