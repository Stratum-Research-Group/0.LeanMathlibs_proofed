import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.HomogeneousComponents
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartLocalization.LocalizationAtPrime
open IsLocalRing AddMonoidAlgebra

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

section

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartLocalization.algebraAtPrime (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) (c : K) (n : Fin r → ℤ)
    (Q : Ideal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) [Q.IsPrime] : Algebra R (Localization.AtPrime Q) :=
  ((algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q)).comp (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n).toRingHom).toAlgebra

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartLocalization.mk'_mul_algebraMap_eq {C S : Type u} [CommRing C] [CommRing S] [Algebra C S] (M : Submonoid C) [IsLocalization M S]
    (c d : C) (hd : d ∈ M) (e f : C) (h : c * e = d * f) :
    IsLocalization.mk' S c (⟨d, hd⟩ : M) * algebraMap C S e = algebraMap C S f := by
  have hu : IsUnit (algebraMap C S d) := IsLocalization.map_units S (⟨d, hd⟩ : M)
  refine (hu.mul_left_inj).1 ?_
  have hs := IsLocalization.mk'_spec S c (⟨d, hd⟩ : M)
  calc IsLocalization.mk' S c (⟨d, hd⟩ : M) * algebraMap C S e * algebraMap C S d
      = (IsLocalization.mk' S c (⟨d, hd⟩ : M) * algebraMap C S d) * algebraMap C S e := by ring
    _ = algebraMap C S (c * e) := by rw [hs, map_mul]
    _ = algebraMap C S f * algebraMap C S d := by rw [h, map_mul, mul_comm]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartLocalization.isLocalization_atPrime_comap (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) {c : K} (n : Fin r → ℤ) (hc : c ≠ 0)
    (hg : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hgZ : (⟨_, hg⟩ : R) ∈ Z)
    (Q : Ideal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) [Q.IsPrime] (hgQ : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n ⟨_, hg⟩ ∉ Q) :
    @IsLocalization R _ (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n)).primeCompl (Localization.AtPrime Q) _ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartLocalization.algebraAtPrime R Z c n Q) := by
  letI := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartLocalization.algebraAtPrime R Z c n Q
  have halg : ∀ x : R, algebraMap R (Localization.AtPrime Q) x =
      algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) _ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n x) := fun _ => rfl
  set gR : R := ⟨_, hg⟩ with hgR
  have hout : ∀ (M : ℕ) (x' : R) (d : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n), d ∉ Q → (d : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (x' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ M →
      _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n x' ∉ Q := by
    intro M x' d hd hdx
    have e : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n x' = d * _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n gR ^ M := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow, hdx]
      show (x' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (x' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ M * (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M
      rw [mul_assoc, mul_comm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ M), _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.single_pow_mul_monomialInverse_pow hc n M, mul_one]
    rw [e]
    exact fun h => ((Ideal.IsPrime.mem_or_mem ‹_› h).elim hd (fun h' => hgQ (Ideal.IsPrime.mem_of_pow_mem ‹_› M h')))
  rw [isLocalization_iff]
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} h => ?_⟩
  · rw [halg]
    exact IsLocalization.map_units (Localization.AtPrime Q) (⟨_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n y, y.2⟩ : Q.primeCompl)
  · obtain ⟨⟨c1, d⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl z
    obtain ⟨N, x, -, hx⟩ := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_of_mem_monomialChart R Z n hc hg hgZ c1.2
    obtain ⟨M, x', -, hx'⟩ := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_of_mem_monomialChart R Z n hc hg hgZ (d : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n).2
    have hx'Q := hout M x' d d.2 hx'
    have ht : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n (x' * gR ^ N) ∉ Q := by
      rw [map_mul, map_pow]
      exact fun h => ((Ideal.IsPrime.mem_or_mem ‹_› h).elim hx'Q
        (fun h' => hgQ (Ideal.IsPrime.mem_of_pow_mem ‹_› N h')))
    refine ⟨⟨x * gR ^ M, ⟨x' * gR ^ N, ht⟩⟩, ?_⟩
    show IsLocalization.mk' (Localization.AtPrime Q) c1 d * algebraMap R _ (x' * gR ^ N) =
      algebraMap R _ (x * gR ^ M)
    rw [halg, halg]
    refine _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartLocalization.mk'_mul_algebraMap_eq Q.primeCompl c1 d d.2 _ _ (Subtype.ext ?_)
    simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, Subalgebra.coe_inclusion, hx, hx']
    show (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ N * ((x' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N) =
      (x' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ M * ((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M)
    have h1 := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.single_pow_mul_monomialInverse_pow hc n N
    have h2 := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.single_pow_mul_monomialInverse_pow hc n M
    calc (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ N * ((x' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N)
        = (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x' * ((AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ N) := by ring
      _ = (x' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ M * ((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M) := by
        rw [h1, mul_one]
        calc (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x' = (x' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x * ((AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M *
            _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ M) := by rw [h2, mul_one, mul_comm]
          _ = _ := by ring
  · rw [halg, halg] at h
    have h' := IsLocalization.injective (Localization.AtPrime Q) (Ideal.primeCompl_le_nonZeroDivisors Q) h
    refine ⟨1, ?_⟩
    rw [OneMemClass.coe_one, one_mul, one_mul]
    exact Subtype.ext (congrArg (fun z : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n => (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) h')

end

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.localization_monomialChart_equiv_of_notMem (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) {c : K} (n : Fin r → ℤ) (hc : c ≠ 0)
    (hg : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hgZ : (⟨_, hg⟩ : R) ∈ Z)
    (Q : Ideal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) [Q.IsPrime] (hgQ : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n ⟨_, hg⟩ ∉ Q) :
    ∃ e : Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n)) ≃+* Localization.AtPrime Q,
      ∀ x : R, e (algebraMap R _ x) = algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) _ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n x) := by
  letI := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartLocalization.algebraAtPrime R Z c n Q
  haveI := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartLocalization.isLocalization_atPrime_comap R Z n hc hg hgZ Q hgQ
  exact ⟨(IsLocalization.algEquiv (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n)).primeCompl
    (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n))) (Localization.AtPrime Q)).toRingEquiv,
    fun x => (IsLocalization.algEquiv (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n)).primeCompl
      (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n))) (Localization.AtPrime Q)).commutes x⟩

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartLocalization.LocalizationAtPrime
