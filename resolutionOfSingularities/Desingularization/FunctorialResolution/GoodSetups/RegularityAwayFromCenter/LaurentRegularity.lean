import Desingularization.FunctorialResolution.ChainConstruction.LaurentTorus.LaurentTorus
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RegularityTransfer.RegularityTransfer
import Desingularization.FunctorialResolution.RegularityAlongSmooth.BaseAndFiberCriterion
import Desingularization.FunctorialResolution.RegularityUnderFlatMaps.ClosedFiberCriterion
namespace Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.LaurentRegularity
universe u

open Polynomial

section

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.smooth_laurent_polynomial (R : Type u) [CommRing R] : Algebra.Smooth R (LaurentPolynomial R) := by
  haveI : Algebra.Smooth R R[X] := {}
  haveI : Algebra.Smooth R[X] (LaurentPolynomial R) := Algebra.Smooth.of_isLocalization_Away (X : R[X])
  haveI : IsScalarTower R R[X] (LaurentPolynomial R) :=
    IsScalarTower.of_algebraMap_eq fun r => by simp [LaurentPolynomial.algebraMap_eq_toLaurent]
  exact Algebra.Smooth.comp R R[X] (LaurentPolynomial R)

noncomputable def _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.finsuppFinTwoEquivProd : (Fin 2 →₀ ℤ) ≃+ ℤ × ℤ :=
  AddEquiv.ofBijective _root_.Desingularization.FunctorialResolution.ChainConstruction.LaurentTorus.finsuppToProd
    ⟨_root_.Desingularization.FunctorialResolution.ChainConstruction.LaurentTorus.finsuppToProd_injective, fun p => ⟨_, _root_.Desingularization.FunctorialResolution.ChainConstruction.LaurentTorus.finsuppToProd_single_add_single p⟩⟩

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.smooth_laurent_two_variables (R : Type u) [CommRing R] : Algebra.Smooth R (AddMonoidAlgebra R (Fin 2 →₀ ℤ)) := by
  haveI := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.smooth_laurent_polynomial R
  haveI := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.smooth_laurent_polynomial (LaurentPolynomial R)
  haveI : Algebra.Smooth R (AddMonoidAlgebra (AddMonoidAlgebra R ℤ) ℤ) :=
    Algebra.Smooth.comp R (LaurentPolynomial R) (LaurentPolynomial (LaurentPolynomial R))
  exact Algebra.Smooth.of_equiv
    ((AddMonoidAlgebra.curryAlgEquiv R (A := R) (M := ℤ) (N := ℤ)).symm.trans
      (AddMonoidAlgebra.domCongr R R _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.finsuppFinTwoEquivProd.symm))

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.isRegularLocalRing_of_laurent_two_variables {R : Type u} [CommRing R] (hN : IsNoetherianRing (AddMonoidAlgebra R (Fin 2 →₀ ℤ)))
    (h : ∀ (P : Ideal (AddMonoidAlgebra R (Fin 2 →₀ ℤ))) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P))
    (p : Ideal R) [p.IsPrime] : IsRegularLocalRing (Localization.AtPrime p) := by
  haveI : Algebra.Smooth R (AddMonoidAlgebra R (Fin 2 →₀ ℤ)) := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.smooth_laurent_two_variables R
  let aug : AddMonoidAlgebra R (Fin 2 →₀ ℤ) →ₐ[R] R := AddMonoidAlgebra.lift R R (Fin 2 →₀ ℤ) 1
  let Q : Ideal (AddMonoidAlgebra R (Fin 2 →₀ ℤ)) := p.comap aug
  haveI : Q.IsPrime := Ideal.comap_isPrime _ _
  haveI : Q.LiesOver p := ⟨by
    ext x
    show x ∈ p ↔ aug (algebraMap R (AddMonoidAlgebra R (Fin 2 →₀ ℤ)) x) ∈ p
    rw [AlgHom.commutes]; rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver p Q
  haveI : IsNoetherianRing (Localization.AtPrime Q) := IsLocalization.isNoetherianRing Q.primeCompl _ hN
  haveI : IsNoetherianRing (Localization.AtPrime p) := _root_.Desingularization.FunctorialResolution.RegularityAlongSmooth.noetherian_base_of_smooth p Q
  exact (_root_.Desingularization.FunctorialResolution.RegularityAlongSmooth.smooth_regular_iff _root_.Desingularization.FunctorialResolution.RegularityUnderFlatMaps.regular_iff_of_flat_of_regular_closedFiber p Q).mpr (h Q)

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.isRegularLocalRing_of_smooth_over_polynomial {k S : Type u} [Field k] [CommRing S] (I : Algebra k[X] S) (h : @Algebra.Smooth k[X] _ S _ I)
    (P : Ideal S) [P.IsPrime] : IsRegularLocalRing (Localization.AtPrime P) := by
  letI := I
  letI : Algebra k S := ((algebraMap k[X] S).comp (algebraMap k k[X])).toAlgebra
  haveI : IsScalarTower k k[X] S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.Smooth k k[X] := {}
  haveI : Algebra.Smooth k S := Algebra.Smooth.comp k k[X] S
  exact _root_.Desingularization.FunctorialResolution.RegularityAlongSmooth.regular_of_smooth_over_field _root_.Desingularization.FunctorialResolution.RegularityUnderFlatMaps.regular_iff_of_flat_of_regular_closedFiber k S P

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.normalizedBlowupChart_eq_top_of_one_mem {S : Type u} [CommRing S] (J : Ideal S) (j : S) (h : (1 : S) ∈ J) :
    _root_.Desingularization.FunctorialResolution.normalizedBlowupChart J j = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hinv : IsLocalization.Away.invSelf j ∈ _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j :=
    Algebra.subset_adjoin ⟨1, h, by rw [map_one, one_mul]⟩
  obtain ⟨n, a, hx⟩ := IsLocalization.Away.surj j x
  have hx' : x = algebraMap S (Localization.Away j) a * IsLocalization.Away.invSelf j ^ n := by
    rw [← hx, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  have hmem : x ∈ _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j := by
    rw [hx']
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) (Subalgebra.pow_mem _ hinv n)
  exact isIntegral_algebraMap (R := _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) (x := ⟨x, hmem⟩)

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.isRegularLocalRing_localization_away {C : Type u} [CommRing C] (f : C)
    (h : ∀ (P : Ideal C) [P.IsPrime], f ∉ P → IsRegularLocalRing (Localization.AtPrime P))
    (P : Ideal (Localization.Away f)) [P.IsPrime] : IsRegularLocalRing (Localization.AtPrime P) := by
  have hf : f ∉ P.comap (algebraMap C (Localization.Away f)) := fun hm =>
    Ideal.IsPrime.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_comap.1 hm)
      (IsLocalization.Away.algebraMap_isUnit f))
  haveI : (P.comap (algebraMap C (Localization.Away f))).IsPrime := Ideal.comap_isPrime _ _
  haveI := h _ hf
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers f) P).toRingEquiv

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.isRegularLocalRing_subalgebra_of_eq_top {R C : Type u} [CommRing R] [CommRing C] [Algebra R C] (N : Subalgebra R C) (hN : N = ⊤)
    (h : ∀ (P : Ideal C) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P))
    (P : Ideal N) [P.IsPrime] : IsRegularLocalRing (Localization.AtPrime P) := by
  subst hN
  let e : C ≃+* (⊤ : Subalgebra R C) := (Subalgebra.topEquiv (R := R) (A := C)).symm.toRingEquiv
  exact _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.RegularityTransfer.isRegularLocalRing_of_ringEquiv e P _ rfl (h _)

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.isNoetherianRing_subalgebra_of_eq_top {R C : Type u} [CommRing R] [CommRing C] [Algebra R C] (N : Subalgebra R C) (hN : N = ⊤)
    [IsNoetherianRing C] : IsNoetherianRing N := by
  subst hN
  exact isNoetherianRing_of_ringEquiv C (Subalgebra.topEquiv (R := R) (A := C)).symm.toRingEquiv

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.isRegularLocalRing_of_subalgebra_eq_top {R C : Type u} [CommRing R] [CommRing C] [Algebra R C] (N : Subalgebra R C) (hN : N = ⊤)
    (h : ∀ (P : Ideal N) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P))
    (P : Ideal C) [P.IsPrime] : IsRegularLocalRing (Localization.AtPrime P) := by
  subst hN
  let e : (⊤ : Subalgebra R C) ≃+* C := (Subalgebra.topEquiv (R := R) (A := C)).toRingEquiv
  exact _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.RegularityTransfer.isRegularLocalRing_of_ringEquiv e P _ rfl (h _)

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.isRegularLocalRing_of_ringEquiv {C R : Type u} [CommRing C] [CommRing R] (ψ : C ≃+* R)
    (h : ∀ (P : Ideal C) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P))
    (q : Ideal R) [q.IsPrime] : IsRegularLocalRing (Localization.AtPrime q) := by
  haveI : (q.comap ψ).IsPrime := Ideal.comap_isPrime _ _
  exact _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.RegularityTransfer.isRegularLocalRing_of_ringEquiv ψ q _ rfl (h _)

end

end Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.LaurentRegularity
