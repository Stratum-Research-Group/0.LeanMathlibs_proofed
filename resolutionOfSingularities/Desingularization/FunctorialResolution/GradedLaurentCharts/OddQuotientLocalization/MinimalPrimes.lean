import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.LargestHomogeneousSubideal
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.ZeroPartParameters
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ContractionSpans
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.SquaredPi
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ZeroPartDegrees
import Desingularization.FunctorialResolution.GradedLaurentCharts.ParityAdaptedParameters
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.MinimalPrimes
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

open IsLocalRing

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ringKrullDim_le_one_of_minimalPrime {A : Type u} [CommRing A] [IsNoetherianRing A] {I P : Ideal A} [hPp : P.IsPrime]
    (hP : P ∈ I.minimalPrimes) {y : A} (hy : y ∈ P)
    (hI : I.map (algebraMap A (Localization.AtPrime P)) = Ideal.span {algebraMap A (Localization.AtPrime P) y}) :
    ringKrullDim (Localization.AtPrime P) ≤ 1 := by
  haveI : IsNoetherianRing (Localization.AtPrime P) := IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have hm : maximalIdeal (Localization.AtPrime P) ∈
      (Ideal.span ((({algebraMap A (Localization.AtPrime P) y} : Finset _)) : Set (Localization.AtPrime P))).minimalPrimes := by
    rw [Finset.coe_singleton]
    refine ⟨⟨inferInstance, ?_⟩, fun q hq hqm => ?_⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff, ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hy
    · haveI := hq.1
      have h1 : I ≤ q.comap (algebraMap A (Localization.AtPrime P)) := by
        refine le_trans Ideal.le_comap_map (Ideal.comap_mono ?_)
        rw [hI]; exact hq.2
      have h2 : q.comap (algebraMap A (Localization.AtPrime P)) ≤ P := by
        exact (Ideal.comap_mono hqm).trans (Localization.AtPrime.under_maximalIdeal (I := P)).le
      have h3 := hP.2 ⟨Ideal.comap_isPrime _ _, h1⟩ h2
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact le_trans (Ideal.map_mono h3) Ideal.map_comap_le
  have h := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm
  rw [Finset.card_singleton] at h
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  exact_mod_cast h

variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.minimalPrime_homogeneous (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {J Q : Ideal R} (hJ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R J) (hQ : Q ∈ J.minimalPrimes) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R Q := by
  have hle : J ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal hR Q := by
    intro x hx
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_subalgebraComponent hR x]
    exact Ideal.sum_mem _ fun n _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_largestHomogeneousSubideal hR (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component n _) (hQ.1.2 (hJ _ hx n _))
  have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal hR Q = Q := le_antisymm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal_le _ _) (hQ.2 ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal_isPrime hR hQ.1.1, hle⟩ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal_le _ _))
  rw [← e]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousIdeal_largestHomogeneousSubideal hR Q

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.tauData_of_mem {Dset : Finset (Fin r)} {τ : Fin r → K} (hD : D ∈ Dset)
    (hτ : ∀ D ∈ Dset, τ D ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D) ∈ R ∧ AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ R ∧
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R (τ D) (2 • Pi.single D 1) :=
  ⟨(hτ D hD).1, by simp, (hτ D hD).2.1, (hτ D hD).2.2.1⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.no_common_minimalPrime_zeroPart {s : ℕ} {zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ} {τ : Fin r → K}
    {Dset : Finset (Fin r)} {dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hD : D ∈ Dset) (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG) :
    ∀ D1 ∈ Dset.erase D, ∀ D0 ∉ Dset.erase D,
      ∀ Q ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D1 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (cπ ^ 2 * τ D ^ (-(nπ D))) (2 • nπ - (nπ D) • (2 • Pi.single D 1))).minimalPrimes,
        ¬ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (if D0 = D then _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorContraction D R cπ nπ else _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D R (dG D0)) ≤ Q := by
  have hR := hI.1
  have hN := hI.2.1
  have hdh := hI.2.2.2.2.1
  have hc := hI.2.2.2.2.2.2.2.1
  have hπ := hI.2.2.2.2.2.2.2.2.1
  have hnc := hI.2.2.2.2.2.2.2.2.2.2.2.1
  have hτ := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ht := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.tauData_of_mem hD hτ
  intro D1 hD1 D0 hD0 Q hQ hle
  obtain ⟨hne1, hD1s⟩ := Finset.mem_erase.1 hD1
  have hu1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D1 ∈ R := (hτ D1 hD1s).2.2.2
  have hH1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D1 R cπ nπ) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.divisorIdeal_homogeneous hR hc hπ D1 hu1
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.divisorIdeal_zeroPart_eq_comap ht hc hπ hne1 hu1] at hQ
  haveI := hQ.1.1
  have hR0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPart_graded (D := D) hR
  have hQh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) Q := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.minimalPrime_homogeneous hR0 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.comap_homogeneous hH1) hQ
  obtain ⟨P, hPp, -, hcP⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.exists_homogeneous_prime_comap_eq hR Q hQh
  haveI := hPp
  have hH1P : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D1 R cπ nπ ≤ P := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_of_comap_zeroPart_le hR ht hH1 (by rw [hcP]; exact hQ.1.2)
  obtain ⟨P', hP'min, hP'le⟩ := Ideal.exists_minimalPrimes_le hH1P
  haveI := hP'min.1.1
  have hle' : P'.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) ≤ Q := hcP ▸ Ideal.comap_mono hP'le
  have hcP' : P'.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) = Q :=
    le_antisymm hle' (hQ.2 ⟨Ideal.comap_isPrime _ _, Ideal.comap_mono hP'min.1.2⟩ hle')
  by_cases hD0D : D0 = D
  · rw [if_pos hD0D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.span_divisorContraction_eq_comap] at hle
    have hHD : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.divisorIdeal_homogeneous hR hc hπ D (hτ D hD).2.2.2
    have hDP' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ ≤ P' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_of_comap_zeroPart_le hR ht hHD (by rw [hcP']; exact hle)
    have hP'h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.minimalPrime_homogeneous hR hH1 hP'min
    have hL := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_parityAdapted_regularParameters k K r R s zG cπ nπ τ Dset dG hI P' hP'h
    obtain ⟨d, y, -, hrsp, σ, hσ, -, -, hHgen, -⟩ := hL
    let a : {D' : Dset // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D'.1 R cπ nπ ≤ P'} := ⟨⟨D1, hD1s⟩, hP'min.1.2⟩
    let b : {D' : Dset // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D'.1 R cπ nπ ≤ P'} := ⟨⟨D, hD⟩, hDP'⟩
    have hab : σ (Sum.inr a) ≠ σ (Sum.inr b) := by
      intro h
      have := hσ h
      simp only [Sum.inr.injEq, a, b, Subtype.mk.injEq] at this
      exact hne1 this
    have hdim := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ringKrullDim_le_one_of_minimalPrime hP'min (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.parameter_mem hrsp _) (hHgen a).2.2
    rw [hrsp.2] at hdim
    have hd : d ≤ 1 := by exact_mod_cast hdim
    exact hab (Fin.ext (by have := (σ (Sum.inr a)).isLt; have := (σ (Sum.inr b)).isLt; omega))
  · rw [if_neg hD0D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.span_contraction_eq_comap] at hle
    have hD0s : D0 ∉ Dset := fun h => hD0 (Finset.mem_erase.2 ⟨hD0D, h⟩)
    exact hnc D1 hD1s D0 hD0s P' hP'min (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_of_comap_zeroPart_le hR ht (hdh D0 hD0s) (by rw [hcP']; exact hle))

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.MinimalPrimes
