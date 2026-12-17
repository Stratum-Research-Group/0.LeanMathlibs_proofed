import Mathlib
import Desingularization.FunctorialResolution.Ingredients.FlatDescentAndRegularity
import Desingularization.StatementDefinitionsSupplement
open IsLocalRing TensorProduct

universe u

namespace Desingularization.FunctorialResolution.RegularityAlongSmooth

def RegularOfSmoothOverField : Prop :=
  ∀ (K S : Type u) [Field K] [CommRing S] [Algebra K S] [Algebra.Smooth K S] (Q : Ideal S) [Q.IsPrime],
    IsRegularLocalRing (Localization.AtPrime Q)

theorem isNoetherianRing_of_faithfullyFlat (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] [IsNoetherianRing B] : IsNoetherianRing A := by
  rw [isNoetherianRing_iff, isNoetherian_iff] at *
  have hmono : StrictMono (Ideal.map (algebraMap A B) : Ideal A → Ideal B) :=
    Monotone.strictMono_of_injective (fun _ _ h => Ideal.map_mono h)
      Ideal.map_injective_of_faithfullyFlat
  exact hmono.wellFoundedGT

theorem regular_localization_congr {S : Type*} [CommRing S] {I J : Ideal S} [I.IsPrime] [J.IsPrime] (h : I = J)
    (hI : IsRegularLocalRing (Localization.AtPrime I)) : IsRegularLocalRing (Localization.AtPrime J) := by
  subst h
  exact hI

section

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

theorem exists_fiber_prime (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime] [Q.LiesOver p] :
    ∃ q : PrimeSpectrum (p.Fiber S),
      q.asIdeal.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] p.ResidueField ⊗[R] S) = Q := by
  let e := PrimeSpectrum.preimageEquivFiber R S ⟨p, ‹_›⟩
  have hmem : (⟨Q, ‹_›⟩ : PrimeSpectrum S) ∈
      PrimeSpectrum.comap (algebraMap R S) ⁻¹' {(⟨p, ‹_›⟩ : PrimeSpectrum R)} := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    ext1
    exact (Ideal.over_def Q p).symm
  refine ⟨e ⟨_, hmem⟩, ?_⟩
  have h := congrArg (fun x => x.1.asIdeal) (e.symm_apply_apply ⟨_, hmem⟩)
  exact h

theorem fiber_localization_equiv (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime] [Q.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime Q)] [Localization.AtPrime.IsLiesOverAlgebra p Q]
    (q : Ideal (p.Fiber S)) [q.IsPrime]
    (hq : q.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] p.ResidueField ⊗[R] S) = Q) :
    Nonempty (Localization.AtPrime q ≃+* Localization.AtPrime Q ⧸
      (maximalIdeal (Localization.AtPrime p)).map (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q))) := by
  subst hq
  refine ⟨(Ideal.Fiber.localizationAlgEquivQuotient p q).toRingEquiv.trans (Ideal.quotEquivOfEq ?_)⟩
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]

private theorem isLocalHom_algebraMap_atPrime {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) [p.IsPrime] (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime Q)]
    [Localization.AtPrime.IsLiesOverAlgebra p Q] :
    IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q)) := by
  rw [Localization.AtPrime.IsLiesOverAlgebra.algebraMap_eq]
  infer_instance

theorem regular_iff_base_and_fiber (hRF : Ingredients.RegularIffOfFlatWithRegularClosedFiber.{u}) [Module.Flat R S] (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime]
    [Q.LiesOver p] [Algebra (Localization.AtPrime p) (Localization.AtPrime Q)]
    [Localization.AtPrime.IsLiesOverAlgebra p Q] [IsNoetherianRing (Localization.AtPrime p)]
    [IsNoetherianRing (Localization.AtPrime Q)]
    (hfib : IsRegularLocalRing (Localization.AtPrime Q ⧸
      (maximalIdeal (Localization.AtPrime p)).map (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q)))) :
    IsRegularLocalRing (Localization.AtPrime p) ↔ IsRegularLocalRing (Localization.AtPrime Q) := by
  have := isLocalHom_algebraMap_atPrime p Q
  exact hRF (Localization.AtPrime p) (Localization.AtPrime Q) hfib

end

private theorem regular_of_standardSmooth
    (hRF : Ingredients.RegularIffOfFlatWithRegularClosedFiber.{u}) (K T : Type u) [Field K]
    [CommRing T] [Algebra K T] [Algebra.IsStandardSmooth K T] (P : Ideal T) [P.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime P) := by
  obtain ⟨n, g, -, hg⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial
    ((RingHom.isStandardSmooth_algebraMap (R := K) (S := T)).mpr ‹_›)
  algebraize [g]
  let A₀ := MvPolynomial (Fin n) K
  let p₀ : Ideal A₀ := P.comap (algebraMap A₀ T)
  haveI : p₀.IsPrime := Ideal.comap_isPrime _ _
  haveI : P.LiesOver p₀ := ⟨rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver p₀ P
  have := isLocalHom_algebraMap_atPrime p₀ P
  haveI : Algebra.FiniteType K T := inferInstance
  haveI : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing K T
  haveI : Algebra.FormallyUnramified A₀ (Localization.AtPrime P) :=
    Algebra.FormallyUnramified.comp A₀ T _
  haveI : Algebra.FormallyUnramified (Localization.AtPrime p₀) (Localization.AtPrime P) :=
    Algebra.FormallyUnramified.of_restrictScalars A₀ _ _
  haveI : Algebra.EssFiniteType A₀ (Localization.AtPrime P) := Algebra.EssFiniteType.comp A₀ T _
  haveI : Algebra.EssFiniteType (Localization.AtPrime p₀) (Localization.AtPrime P) :=
    Algebra.EssFiniteType.of_comp A₀ _ _
  have hfib : IsRegularLocalRing (Localization.AtPrime P ⧸
      (maximalIdeal (Localization.AtPrime p₀)).map
        (algebraMap (Localization.AtPrime p₀) (Localization.AtPrime P))) := by
    rw [Algebra.FormallyUnramified.map_maximalIdeal]
    letI := Ideal.Quotient.field (maximalIdeal (Localization.AtPrime P))
    infer_instance
  haveI : IsRegularRing A₀ := inferInstance
  exact (hRF (Localization.AtPrime p₀) (Localization.AtPrime P) hfib).mp inferInstance

theorem regular_of_smooth_over_field (hRF : Ingredients.RegularIffOfFlatWithRegularClosedFiber.{u}) : RegularOfSmoothOverField.{u} := by
  intro K S _ _ _ _ Q _
  obtain ⟨f, hf, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth K Q
  let Q' : Ideal (Localization.Away f) := Q.map (algebraMap S (Localization.Away f))
  have hdisj : Disjoint (Submonoid.powers f : Set S) Q := by
    rwa [Ideal.disjoint_powers_iff_notMem_of_isPrime]
  haveI : Q'.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (.powers f) _ Q ‹_› hdisj
  have h1 := regular_of_standardSmooth hRF K (Localization.Away f) Q'
  have e := IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers f) Q'
  have hc : Q'.comap (algebraMap S (Localization.Away f)) = Q :=
    IsLocalization.under_map_of_isPrime_disjoint (.powers f) _ ‹Q.IsPrime› hdisj
  exact regular_localization_congr hc (IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv)

section

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Algebra.Smooth R S]

theorem noetherian_localization_of_smooth (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime] [Q.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime Q)] [Localization.AtPrime.IsLiesOverAlgebra p Q]
    [IsNoetherianRing (Localization.AtPrime p)] : IsNoetherianRing (Localization.AtPrime Q) := by
  have : Algebra.EssFiniteType R (Localization.AtPrime Q) := Algebra.EssFiniteType.comp R S _
  have : Algebra.EssFiniteType (Localization.AtPrime p) (Localization.AtPrime Q) :=
    Algebra.EssFiniteType.of_comp R _ _
  exact Algebra.EssFiniteType.isNoetherianRing (Localization.AtPrime p) _

theorem noetherian_base_of_smooth (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime] [Q.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime Q)] [Localization.AtPrime.IsLiesOverAlgebra p Q]
    [IsNoetherianRing (Localization.AtPrime Q)] : IsNoetherianRing (Localization.AtPrime p) := by
  have := isLocalHom_algebraMap_atPrime p Q
  have : Module.FaithfullyFlat (Localization.AtPrime p) (Localization.AtPrime Q) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact isNoetherianRing_of_faithfullyFlat _ (Localization.AtPrime Q)

theorem smooth_regular_iff (hRF : Ingredients.RegularIffOfFlatWithRegularClosedFiber.{u}) (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime]
    [Q.LiesOver p] [Algebra (Localization.AtPrime p) (Localization.AtPrime Q)]
    [Localization.AtPrime.IsLiesOverAlgebra p Q] [IsNoetherianRing (Localization.AtPrime p)]
    [IsNoetherianRing (Localization.AtPrime Q)] :
    IsRegularLocalRing (Localization.AtPrime p) ↔ IsRegularLocalRing (Localization.AtPrime Q) := by
  obtain ⟨q, hq⟩ := exists_fiber_prime p Q
  obtain ⟨e⟩ := fiber_localization_equiv p Q q.asIdeal hq
  have h := regular_of_smooth_over_field hRF p.ResidueField (p.Fiber S) q.asIdeal
  exact regular_iff_base_and_fiber hRF p Q (IsRegularLocalRing.of_ringEquiv e)

end

end Desingularization.FunctorialResolution.RegularityAlongSmooth
