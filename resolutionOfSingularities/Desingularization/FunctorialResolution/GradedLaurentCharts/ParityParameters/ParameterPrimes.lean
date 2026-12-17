import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorization
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.ParameterPrimes
section

open IsLocalRing

universe u

variable {S : Type u} [CommRing S] {P : Ideal S} [P.IsPrime] {d : ℕ} {y : Fin d → S}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameter_mem_maximalIdeal (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y) (j : Fin d) :
    algebraMap S (Localization.AtPrime P) (y j) ∈ maximalIdeal (Localization.AtPrime P) := by
  rw [← hrsp.1]
  exact Ideal.subset_span ⟨j, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameters_cotangent_linearIndependent [IsRegularLocalRing (Localization.AtPrime P)] (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y) :
    LinearIndependent (ResidueField (Localization.AtPrime P))
      (fun j => (maximalIdeal (Localization.AtPrime P)).toCotangent ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameter_mem_maximalIdeal hrsp j⟩) :=
  _root_.Desingularization.LogResolution.RegularSystemMonomials.linearIndependent_toCotangent_of_span_eq_maximalIdeal (fun j => algebraMap S (Localization.AtPrime P) (y j)) hrsp.1 hrsp.2
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameter_mem_maximalIdeal hrsp)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameter_not_mem_maximalIdeal_sq [IsRegularLocalRing (Localization.AtPrime P)] (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y) (a : Fin d) :
    algebraMap S (Localization.AtPrime P) (y a) ∉ maximalIdeal (Localization.AtPrime P) ^ 2 := by
  intro h
  exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameters_cotangent_linearIndependent hrsp).ne_zero a ((Ideal.toCotangent_eq_zero _ _).mpr h)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameter_ne_zero [IsRegularLocalRing (Localization.AtPrime P)] (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y) (a : Fin d) :
    algebraMap S (Localization.AtPrime P) (y a) ≠ 0 := by
  intro h
  apply _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameter_not_mem_maximalIdeal_sq hrsp a
  rw [h]
  exact Ideal.zero_mem _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameter_not_mem_span_other [IsRegularLocalRing (Localization.AtPrime P)] (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y) {a b : Fin d}
    (hab : a ≠ b) :
    algebraMap S (Localization.AtPrime P) (y b) ∉
      Ideal.span {algebraMap S (Localization.AtPrime P) (y a)} := by
  intro h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  let A := Localization.AtPrime P
  let v : Fin d → CotangentSpace A := fun j => (maximalIdeal A).toCotangent ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameter_mem_maximalIdeal hrsp j⟩
  have hvb : v b = c • v a := by
    show (maximalIdeal A).toCotangent ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameter_mem_maximalIdeal hrsp b⟩ = c • (maximalIdeal A).toCotangent ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameter_mem_maximalIdeal hrsp a⟩
    rw [← map_smul]
    congr 1
    apply Subtype.ext
    show algebraMap S A (y b) = c * algebraMap S A (y a)
    exact hc.symm
  have hinj : Function.Injective ![b, a] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hli := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameters_cotangent_linearIndependent hrsp).comp ![b, a] hinj
  have e : (fun j => (maximalIdeal A).toCotangent ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameter_mem_maximalIdeal hrsp j⟩) ∘ ![b, a] = ![v b, v a] := by
    ext i
    fin_cases i <;> rfl
  rw [e, LinearIndependent.pair_iff] at hli
  have := hli 1 (-(algebraMap A (ResidueField A) c)) (by
    rw [one_smul, hvb, neg_smul, algebraMap_smul, add_neg_cancel])
  exact one_ne_zero this.1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.span_parameter_isPrime [IsRegularLocalRing (Localization.AtPrime P)] (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y) (a : Fin d) :
    (Ideal.span {algebraMap S (Localization.AtPrime P) (y a)}).IsPrime := by
  have := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameter_mem_maximalIdeal hrsp a) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameter_not_mem_maximalIdeal_sq hrsp a)
  have hd := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain
    (Localization.AtPrime P ⧸ Ideal.span {algebraMap S (Localization.AtPrime P) (y a)})
  exact (Ideal.Quotient.isDomain_iff_prime _).mp hd

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.comap_span_parameter_le (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y) (a : Fin d) :
    (Ideal.span {algebraMap S (Localization.AtPrime P) (y a)}).comap (algebraMap S (Localization.AtPrime P)) ≤ P :=
  fun x hx => (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P x).mp
    ((Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameter_mem_maximalIdeal hrsp a))) hx)

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.ParameterPrimes
