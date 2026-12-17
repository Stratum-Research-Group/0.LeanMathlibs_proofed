import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.LargestHomogeneousSubideal
import Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.DivisorRadical
import Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.ParameterPrimes
import Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.UniqueOddParameter
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.TwoDirections
universe u

section

open AddMonoidAlgebra IsLocalRing

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.homogeneous_degree_unique {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {m m' : Fin r → ℤ} (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f m) (h' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f m') (hf : f ≠ 0) :
    m = m' := by
  have hc : f.coeff ≠ 0 := fun hc => hf (AddMonoidAlgebra.coeff_injective (by rw [hc]; rfl))
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hc
  have e1 := Set.mem_singleton_iff.mp (h (Finset.mem_coe.mpr hx))
  have e2 := Set.mem_singleton_iff.mp (h' (Finset.mem_coe.mpr hx))
  exact e1.symm.trans e2

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.comap_span_parameter_homogeneous (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (P : Ideal R) [P.IsPrime] [IsRegularLocalRing (Localization.AtPrime P)]
    {d : ℕ} {y : Fin d → R} (hy : ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y) (j : Fin d) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R ((Ideal.span {algebraMap R (Localization.AtPrime P) (y j)}).comap
      (algebraMap R (Localization.AtPrime P))) := by
  haveI := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.span_parameter_isPrime hrsp j
  obtain ⟨Q1, hQ1⟩ : ∃ Q1 : Ideal R,
      Q1 = (Ideal.span {algebraMap R (Localization.AtPrime P) (y j)}).comap
        (algebraMap R (Localization.AtPrime P)) :=
    ⟨_, rfl⟩
  rw [← hQ1]
  have hQ1p : Q1.IsPrime := by rw [hQ1]; exact Ideal.comap_isPrime _ _
  have hQ1P : Q1 ≤ P := by rw [hQ1]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.comap_span_parameter_le hrsp j
  have hcp := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal_isPrime hR hQ1p
  have hyj : y j ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal hR Q1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_largestHomogeneousSubideal hR (hy j).choose_spec
    (by rw [hQ1, Ideal.mem_comap]; exact Ideal.mem_span_singleton_self _)
  have hle : Q1 ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal hR Q1 := by
    intro x hx
    rw [hQ1, Ideal.mem_comap] at hx
    have h1 : algebraMap R (Localization.AtPrime P) x ∈
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal hR Q1).map (algebraMap R (Localization.AtPrime P)) :=
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ hyj))) hx
    have h2 := IsLocalization.under_map_of_isPrime_disjoint P.primeCompl (Localization.AtPrime P) hcp
      (Set.disjoint_left.mpr fun z hz hzQ => hz (hQ1P (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal_le hR Q1 hzQ)))
    rw [← h2]
    exact h1
  rw [le_antisymm hle (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal_le hR Q1)]
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousIdeal_largestHomogeneousSubideal hR Q1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.false_of_parameter_odd_in_two_directions (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {Dset : Finset (Fin r)}
    (hu : ∀ E ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate E ∈ R) (hRoot : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization R cπ nπ Dset)
    (P : Ideal R) [P.IsPrime] [IsRegularLocalRing (Localization.AtPrime P)]
    {d : ℕ} {y : Fin d → R} (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y) {D D' : Fin r} (hD : D ∈ Dset) (hD' : D' ∈ Dset)
    (hne : D' ≠ D) {j : Fin d} (ho : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (ho' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D' (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (huQ : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D, hu D hD⟩ : R) ∈
      (Ideal.span {algebraMap R (Localization.AtPrime P) (y j)}).comap (algebraMap R (Localization.AtPrime P)))
    (huQ' : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D', hu D' hD'⟩ : R) ∈
      (Ideal.span {algebraMap R (Localization.AtPrime P) (y j)}).comap (algebraMap R (Localization.AtPrime P)))
    (hπQ : (⟨_, hπ⟩ : R) ∉
      (Ideal.span {algebraMap R (Localization.AtPrime P) (y j)}).comap (algebraMap R (Localization.AtPrime P))) :
    False := by
  haveI hsp := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.span_parameter_isPrime hrsp j
  have hA : IsDomain (Localization.AtPrime P) := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  obtain ⟨lam, hl, hlo⟩ := ho
  obtain ⟨lam', hl', hlo'⟩ := ho'
  have hyj0 : (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ≠ 0 := fun h =>
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameter_ne_zero hrsp j (by rw [show y j = 0 from Subtype.ext h, map_zero])
  have hll : lam' = lam := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.homogeneous_degree_unique hl' hl hyj0
  rw [hll] at hlo'
  obtain ⟨h, hh, hfe⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.eq_coordinate_mul_coordinate_of_odd hRoot hu hD hD' hne (y j).2 hl hlo hlo'
  obtain ⟨m, hm⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.exists_pow_mul_mem hc hπ hh
  have e : (⟨_, hπ⟩ : R) ^ m * y j = (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D, hu D hD⟩ : R) * ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D', hu D' hD'⟩ * ⟨_, hm⟩ := by
    apply Subtype.ext
    show (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ m * (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' * ((single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ m * h)
    rw [hfe]
    ring
  rw [Ideal.mem_comap] at huQ huQ'
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.mp huQ
  obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton'.mp huQ'
  have e2 := congrArg (algebraMap R (Localization.AtPrime P)) e
  rw [map_mul, map_mul, map_mul, map_pow, ← hα, ← hβ] at e2
  have e3 : algebraMap R (Localization.AtPrime P) (y j) *
      (algebraMap R (Localization.AtPrime P) ⟨_, hπ⟩ ^ m - algebraMap R (Localization.AtPrime P) (y j) *
        (α * β * algebraMap R (Localization.AtPrime P) ⟨_, hm⟩)) = 0 := by
    linear_combination e2
  rcases mul_eq_zero.mp e3 with h0 | h0
  · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameter_ne_zero hrsp j h0
  · rw [sub_eq_zero] at h0
    have hpm : (⟨_, hπ⟩ : R) ^ m ∈
        (Ideal.span {algebraMap R (Localization.AtPrime P) (y j)}).comap
          (algebraMap R (Localization.AtPrime P)) := by
      rw [Ideal.mem_comap, map_pow, h0]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    exact hπQ ((Ideal.comap_isPrime _ _).mem_of_pow_mem _ hpm)

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.TwoDirections
