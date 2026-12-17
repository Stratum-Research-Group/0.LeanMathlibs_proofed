import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChange
open IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth

def RegularOfSmoothOverField : Prop :=
  ∀ (K S : Type u) [Field K] [CommRing S] [Algebra K S] [Algebra.Smooth K S] (Q : Ideal S) [Q.IsPrime],
    IsRegularLocalRing (Localization.AtPrime Q)

theorem isRegularLocalRing_localization_of_eq {S : Type*} [CommRing S] {I J : Ideal S} [I.IsPrime] [J.IsPrime] (h : I = J)
    (hI : IsRegularLocalRing (Localization.AtPrime I)) : IsRegularLocalRing (Localization.AtPrime J) := by
  subst h; exact hI

section

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

theorem isRegularLocalRing_iff_of_flat_of_regular_closedFiber (hRF : RegularIffOfFlatRegularClosedFiber.{u}) [Module.Flat R S] (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime]
    [Q.LiesOver p] [Algebra (Localization.AtPrime p) (Localization.AtPrime Q)]
    [Localization.AtPrime.IsLiesOverAlgebra p Q] [IsNoetherianRing (Localization.AtPrime p)]
    [IsNoetherianRing (Localization.AtPrime Q)]
    (hfib : IsRegularLocalRing (Localization.AtPrime Q ⧸
      (maximalIdeal (Localization.AtPrime p)).map (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q)))) :
    IsRegularLocalRing (Localization.AtPrime p) ↔ IsRegularLocalRing (Localization.AtPrime Q) := by
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q)) := by
    rw [Localization.AtPrime.IsLiesOverAlgebra.algebraMap_eq]; infer_instance
  exact hRF _ _ hfib

end

theorem regularOfSmoothOverField (hRF : RegularIffOfFlatRegularClosedFiber.{u}) : RegularOfSmoothOverField.{u} := by
  intro K S _ _ _ _ Q _
  obtain ⟨f, hf, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth K Q
  let T := Localization.Away f
  have hdisj : Disjoint ((Submonoid.powers f : Submonoid S) : Set S) (Q : Set S) := by
    rwa [Ideal.disjoint_powers_iff_notMem_of_isPrime]
  let Q' : Ideal T := Q.map (algebraMap S T)
  have : Q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers f) _ _ ‹_› hdisj
  have hQ' : Q'.comap (algebraMap S T) = Q :=
    IsLocalization.under_map_of_isPrime_disjoint (.powers f) _ ‹_› hdisj
  suffices h : IsRegularLocalRing (Localization.AtPrime Q') by
    have e := IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers f) Q'
    exact isRegularLocalRing_localization_of_eq hQ' (IsRegularLocalRing.of_ringEquiv e.toRingEquiv.symm)
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hstd.out
  have : Algebra.IsStandardSmoothOfRelativeDimension P.dimension K T := ⟨⟨ι, σ, ‹_›, ‹_›, P, rfl⟩⟩
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial P.dimension K T
  let A := MvPolynomial (Fin P.dimension) K
  let _ : Algebra A T := g.toRingHom.toAlgebra
  have : Algebra.Etale A T := hg
  let p : Ideal A := Q'.comap (algebraMap A T)
  have : Q'.LiesOver p := ⟨rfl⟩
  let _ := Localization.AtPrime.algebraOfLiesOver p Q'
  have : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing A T
  have : IsNoetherianRing (Localization.AtPrime Q') :=
    IsLocalization.isNoetherianRing Q'.primeCompl _ inferInstance
  have : Algebra.EssFiniteType (Localization.AtPrime p) (Localization.AtPrime Q') := .of_comp A _ _
  have : Algebra.FormallyUnramified A (Localization.AtPrime Q') := .comp _ T _
  have : Algebra.FormallyUnramified (Localization.AtPrime p) (Localization.AtPrime Q') := .of_restrictScalars A _ _
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q')) := by
    rw [Localization.AtPrime.IsLiesOverAlgebra.algebraMap_eq]; infer_instance
  have hfield := Algebra.FormallyUnramified.isField_quotient_map_maximalIdeal
    (R := Localization.AtPrime p) (S := Localization.AtPrime Q')
  let _ := hfield.toField
  have h1 : IsRegularLocalRing (Localization.AtPrime Q' ⧸ (maximalIdeal (Localization.AtPrime p)).map
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q'))) := inferInstance
  have : IsRegularRing A := MvPolynomial.isRegularRing_of_isRegularRing K
  have h2 : IsRegularLocalRing (Localization.AtPrime p) := IsRegularRing.isRegularLocalRing_localization p
  exact (isRegularLocalRing_iff_of_flat_of_regular_closedFiber hRF p Q' h1).mp h2

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth
