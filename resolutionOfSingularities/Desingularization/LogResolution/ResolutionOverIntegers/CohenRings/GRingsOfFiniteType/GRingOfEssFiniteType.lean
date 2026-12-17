import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.GRingsOfFiniteType
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionRingEquivInvariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.RegularAlgebraInvariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionNoetherianComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CharPReduction
open IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

namespace GRingHypotheses

theorem isGRing_of_ringEquiv {S T : Type u} [CommRing S] [CommRing T] (f : S ≃+* T) (h : IsGRing S) : IsGRing T := by
  intro P _
  let P0 : Ideal S := P.comap (f : S →+* T)
  have H : P0.primeCompl.map (f : S →* T) = P.primeCompl := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨f.symm x, ?_, by simp⟩
      show f.symm x ∉ P0
      simp only [P0, Ideal.mem_comap, RingHom.coe_coe, RingEquiv.apply_symm_apply]
      exact hx
  let e : Localization.AtPrime P0 ≃+* Localization.AtPrime P :=
    IsLocalization.ringEquivOfRingEquiv (M := P0.primeCompl) (T := P.primeCompl) _ _ f H
  exact ExistsBlowupRegularAtCharZeroPoints.completionRegularInvariantOfRingEquiv _ _ e (h P0)

theorem charZero_or_exists_charP_prime (K : Type u) [Field K] : Nonempty (CharZero K) ∨ ∃ p : ℕ, p.Prime ∧ CharP K p := by
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with h | h
  · exact Or.inr ⟨p, h, hp⟩
  · subst h
    exact Or.inl ⟨CharP.charP_to_charZero K⟩

theorem isGRing_of_essFiniteType_of_isAdicComplete (h4p : EssFiniteTypeOverCompleteIsGRingFrobeniusFinite.{u}) (hEssFiniteTypeGRingCharZero : EssFiniteTypeOverCompleteIsGRingCharZero.{u}) (C : Type u) [CommRing C] [IsLocalRing C]
    [IsNoetherianRing C] (hC : IsAdicComplete (maximalIdeal C) C)
    (hF : ∀ (p : ℕ) [Fact p.Prime] [CharP (ResidueField C) p], IsFrobeniusFinite p (ResidueField C))
    (D : Type u) [CommRing D] [Algebra C D] [Algebra.EssFiniteType C D] : IsGRing D := by
  rcases charZero_or_exists_charP_prime (ResidueField C) with h0 | ⟨p, hp, hcp⟩
  · obtain ⟨h0⟩ := h0
    haveI : CharZero (ResidueField C) := ⟨fun a b hab => h0.cast_injective hab⟩
    exact hEssFiniteTypeGRingCharZero C hC D
  · haveI : Fact p.Prime := ⟨hp⟩
    exact h4p p C hC (hF p) D

theorem isNoetherianRing_of_essFiniteType (C D : Type u) [CommRing C] [CommRing D] [Algebra C D] [IsNoetherianRing C]
    [Algebra.EssFiniteType C D] : IsNoetherianRing D := by
  haveI : IsNoetherianRing (Algebra.EssFiniteType.subalgebra C D) :=
    Algebra.FiniteType.isNoetherianRing C _
  exact IsLocalization.isNoetherianRing (Algebra.EssFiniteType.submonoid C D) D inferInstance

end GRingHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange.GRingHypotheses in
theorem finiteTypeIsGRingOfFrobeniusFinite_of_essFiniteTypeOverComplete (h1 : IsRegularAlgOfLocalization.{u}) (h2 : IsRegularAlgBaseChange.{u}) (h3 : IsRegularAlgLocalizationTarget.{u})
    (h4p : EssFiniteTypeOverCompleteIsGRingFrobeniusFinite.{u}) (hEssFiniteTypeGRingCharZero : EssFiniteTypeOverCompleteIsGRingCharZero.{u}) (h5 : IsRegularAlgComp.{u}) (h6 : CompletionEquivCompletionTensorLocalization.{u}) : FiniteTypeIsGRingOfFrobeniusFinite.{u} := by
  intro A B _ _ _ _ hN hG hF Q _
  let P : Ideal A := Q.comap (algebraMap A B)
  let R := Localization.AtPrime Q
  let Ah := CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)
  have hA : IsRegularAlgebra A Ah := h1 A (Localization.AtPrime P) Ah P.primeCompl (hG P)
  haveI : Algebra.EssFiniteType A R := Algebra.EssFiniteType.comp A B R
  have hR : IsRegularAlgebra R (R ⊗[A] Ah) := h2 A R Ah hA
  have hmax : (maximalIdeal R).comap (algebraMap A R) = P := by
    have hQ : (maximalIdeal R).comap (algebraMap B R) = Q := Localization.AtPrime.under_maximalIdeal (I := Q)
    rw [IsScalarTower.algebraMap_eq A B R, ← Ideal.comap_comap, hQ]
  obtain ⟨Q', hQ', -, e, he⟩ := h6 A R P hmax
  let C := Localization.AtPrime Q'
  have hC : IsRegularAlgebra R C := h3 R (R ⊗[A] Ah) C Q'.primeCompl hR
  haveI : IsNoetherianRing (Localization.AtPrime P) := IsLocalization.isNoetherianRing P.primeCompl _ hN
  obtain ⟨hAhN, hAhC, ⟨eκ⟩⟩ := completionIsNoetherianComplete (Localization.AtPrime P)
  haveI := hAhN
  have hFAh : ∀ (p : ℕ) [Fact p.Prime] [CharP (ResidueField Ah) p], IsFrobeniusFinite p (ResidueField Ah) := by
    intro p _ _
    haveI : CharP P.ResidueField p := charP_of_injective_ringHom (eκ : ResidueField Ah →+* _).injective p
    exact ReductionToStalks.isFrobeniusFinite_of_ringEquiv p eκ.symm (hF P p)
  have hD0 : IsGRing (Ah ⊗[A] R) := isGRing_of_essFiniteType_of_isAdicComplete h4p hEssFiniteTypeGRingCharZero Ah hAhC hFAh (Ah ⊗[A] R)
  have hD : IsGRing (R ⊗[A] Ah) := isGRing_of_ringEquiv (Algebra.TensorProduct.comm A Ah R).toRingEquiv hD0
  haveI : IsNoetherianRing (Ah ⊗[A] R) := isNoetherianRing_of_essFiniteType Ah (Ah ⊗[A] R)
  have : IsNoetherianRing (R ⊗[A] Ah) :=
    isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm A Ah R).toRingEquiv
  haveI : IsNoetherianRing C := IsLocalization.isNoetherianRing Q'.primeCompl _ inferInstance
  haveI : IsNoetherianRing (CohenStructureAndGRings.LocalCompletion C) := (completionIsNoetherianComplete C).1
  have hCC : IsRegularAlgebra C (CohenStructureAndGRings.LocalCompletion C) := hD Q'
  have hRC : IsRegularAlgebra R (CohenStructureAndGRings.LocalCompletion C) := h5 R C (CohenStructureAndGRings.LocalCompletion C) hC hCC
  refine ExistsBlowupRegularAtCharZeroPoints.isRegularAlgebra_of_ringEquiv (RingEquiv.refl R) e.symm ?_ hRC
  intro r
  apply e.injective
  rw [RingEquiv.apply_symm_apply, he, RingEquiv.refl_apply, IsScalarTower.algebraMap_apply R C (CohenStructureAndGRings.LocalCompletion C),
    IsScalarTower.algebraMap_apply R (R ⊗[A] Ah) C]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange
