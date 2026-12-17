import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularQuotientOfLinearIndependent
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularLocalizationPolynomial
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.JacobianCotangentIndependence
namespace Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular
open IsLocalRing MvPolynomial

universe u

theorem isRegularLocalRing_localization_of_submersivePresentation {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {ι σ : Type}
    [Finite ι] [Finite σ] (P : Algebra.SubmersivePresentation R S ι σ) (q : Ideal S) [q.IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime (q.comap (algebraMap R S)))) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  classical
  have := Fintype.ofFinite σ
  let Q := q.comap (algebraMap P.Ring S)
  have hB : IsRegularLocalRing (Localization.AtPrime Q) := by
    refine isRegularLocalRing_localization_mvPolynomial_of_comap R ι Q (isRegularLocalRing_localization_of_eq ?_ hreg)
    ext x
    simp [Q, Ideal.mem_comap]
  have hrel : ∀ j, P.relation j ∈ Q := fun j => by
    simp [Q, Ideal.mem_comap, P.algebraMap_apply, P.aeval_val_relation]
  have hr : ∀ j, algebraMap _ (Localization.AtPrime Q) (P.relation j) ∈ maximalIdeal _ :=
    fun j => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q _).mpr (hrel j)
  have hdet : (Matrix.of fun k j => pderiv (P.map k) (P.relation j)).det ∉ Q := by
    intro h
    have hu := P.jacobian_isUnit
    rw [P.jacobian_eq_jacobiMatrix_det] at hu
    have hJ : P.jacobiMatrix = Matrix.of fun k j => pderiv (P.map k) (P.relation j) := by
      ext k j; simp [P.jacobiMatrix_apply]
    rw [hJ] at hu
    exact (‹q.IsPrime›).ne_top (Ideal.eq_top_of_isUnit_mem q h hu)
  have hli := linearIndependent_toCotangent_of_det_pderiv_notMem P.relation P.map Q hrel hdet hr
  obtain ⟨_, hC⟩ := exists_isRegularLocalRing_quotient_span_of_linearIndependent _ hr hli
  let φ := Localization.localRingHom Q q (algebraMap P.Ring S) rfl
  have hφ : Function.Surjective φ :=
    RingHom.surjective_localRingHom_of_surjective _ P.algebraMap_surjective q
  have hT : Submonoid.map (algebraMap P.Ring S) Q.primeCompl = q.primeCompl :=
    Submonoid.map_comap_eq_of_surjective (f := algebraMap P.Ring S) P.algebraMap_surjective
      q.primeCompl
  have hker : RingHom.ker φ =
      Ideal.span (Set.range fun j => algebraMap _ (Localization.AtPrime Q) (P.relation j)) := by
    have hm := IsLocalization.ker_map (M := Q.primeCompl) (S := Localization.AtPrime Q)
      (Localization.AtPrime q) (algebraMap P.Ring S) hT
    refine hm.trans ?_
    have hk : RingHom.ker (algebraMap P.Ring S) = Ideal.span (Set.range P.relation) :=
      P.span_range_relation_eq_ker.symm
    rw [hk, Ideal.map_span, ← Set.range_comp]
    rfl
  exact IsRegularLocalRing.of_ringEquiv
    ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ))

theorem isRegularLocalRing_localization_of_isSmoothAt {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] (q : Ideal S) [q.IsPrime] [Algebra.IsSmoothAt R q]
    (hreg : IsRegularLocalRing (Localization.AtPrime (q.comap (algebraMap R S)))) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  obtain ⟨f, hf, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth R q
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hstd.out
  let S' := Localization.Away f
  let q' := q.map (algebraMap S S')
  have hdisj : Disjoint (Submonoid.powers f : Set S) q :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr hf
  have : q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers f) S' q ‹_› hdisj
  have hcomap : q'.comap (algebraMap S S') = q :=
    IsLocalization.under_map_of_isPrime_disjoint (.powers f) S' ‹_› hdisj
  have hreg' : IsRegularLocalRing (Localization.AtPrime (q'.comap (algebraMap R S'))) := by
    refine isRegularLocalRing_localization_of_eq ?_ hreg
    rw [IsScalarTower.algebraMap_eq R S S', ← Ideal.comap_comap, hcomap]
  have h1 := isRegularLocalRing_localization_of_submersivePresentation P q' hreg'
  have : IsLocalization.AtPrime (Localization.AtPrime q') q := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Submonoid.powers f) (Localization.AtPrime q') q'
    exact hcomap.symm
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv q.primeCompl
    (Localization.AtPrime q') (Localization.AtPrime q)).toRingEquiv

theorem isRegularRing_of_smooth {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [IsRegularRing R]
    [Algebra.Smooth R S] : IsRegularRing S := by
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  rw [isRegularRing_iff]
  intro q _
  have : Algebra.IsSmoothAt R q := by
    show (⟨q, ‹_›⟩ : PrimeSpectrum S) ∈ Algebra.smoothLocus R S
    rw [Algebra.smoothLocus_eq_univ]; trivial
  exact isRegularLocalRing_localization_of_isSmoothAt (R := R) q inferInstance

end Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular
