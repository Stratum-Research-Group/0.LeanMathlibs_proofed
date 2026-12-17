import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.TaylorExpansionConditions
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ChartRingHomKernel.ChartRingHomKernel
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
namespace BinomialSeriesExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

section
variable {l : IntermediateField k Ω} (S : MonomialChart w l)

theorem valuation_le_one {f : Ω} (hf : f ∈ S.R) : w f ≤ 1 := by
  obtain ⟨B, hB, hR⟩ := S.aff
  have hc : f ∈ valuationCenter w B := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, _, h1, rfl⟩ := hc
  rw [map_div₀, h1, div_one]
  exact hB.2.1 g hg

theorem parameter_mem (j : S.Index) : S.parameter j ∈ S.R := by
  rcases j with j | j | j
  · exact (S.x_mem j).1
  · exact (S.y_mem j).1
  · exact S.W_mem j

theorem coordinate_ne_zero (j : Fin S.r) : S.x j ≠ 0 := by
  intro h0
  have hp := S.prod_eq
  rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, mul_zero] at hp
  exact S.pi_ne ((map_eq_zero_iff _ (algebraMap k Ω).injective).1 hp.symm)

noncomputable def valuationRingUniformizer : valuationRing k w := ⟨S.π, S.pi_lt.le⟩

theorem range_aeval_eq : Set.range (translatedCoordinate S) = insert S.x0 (Set.range S.parameter) := by
  ext z
  constructor
  · rintro ⟨o, rfl⟩
    cases o with
    | none => exact Set.mem_insert _ _
    | some j => exact Set.mem_insert_of_mem _ ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some j, rfl⟩

theorem chartRingHom_eq : S.base = (MvPolynomial.aeval (R := valuationRing k w) (translatedCoordinate S)).range := by
  rw [← Algebra.adjoin_range_eq_range_aeval, range_aeval_eq]; rfl

theorem chartRingHom_surjective {b : Ω} (hb : b ∈ S.base) : ∃ c, MvPolynomial.aeval (R := valuationRing k w) (translatedCoordinate S) c = b := by
  rw [chartRingHom_eq] at hb
  exact hb

theorem aeval_mem_ideal (c : MvPolynomial (Option S.Index) (valuationRing k w)) : MvPolynomial.aeval (translatedCoordinate S) c ∈ S.base := by
  rw [chartRingHom_eq]
  exact ⟨c, rfl⟩

theorem chartRingHom_independent (hind : AlgebraicIndependent k S.parameter) :
    Function.Injective (MvPolynomial.aeval (R := valuationRing k w) S.parameter) :=
  hind.restrictScalars (R := valuationRing k w) Subtype.val_injective

theorem map_eq_of_spec (hind : AlgebraicIndependent k S.parameter) {T : Type*} [CommRing T] [IsDomain T] [Algebra (valuationRing k w) T]
    (P : Option S.Index → T) (hP : P none * ∏ j, P (some (Sum.inl j)) = algebraMap (valuationRing k w) T (valuationRingUniformizer S))
    (hP0 : ∏ j, P (some (Sum.inl j)) ≠ 0) {H1 H2 : (MvPolynomial (Option S.Index) (valuationRing k w))[X]}
    (e : specialization H1 (translatedCoordinate S) = specialization H2 (translatedCoordinate S)) :
    H1.map (MvPolynomial.aeval P).toRingHom = H2.map (MvPolynomial.aeval P).toRingHom := by
  rw [← sub_eq_zero, ← Polynomial.map_sub]
  rw [specialization, specialization, ← sub_eq_zero, ← Polynomial.map_sub] at e
  ext n
  rw [Polynomial.coeff_map, Polynomial.coeff_zero]
  have hn := congrArg (fun F => Polynomial.coeff F n) e
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hn
  exact PositiveCharacteristic.ChartRingKernel.ker_chartRingHom_eq (fun j => Sum.inl j) (valuationRingUniformizer S) S.parameter S.x0 (chartRingHom_independent S hind) S.prod_eq P hP hP0 _ hn

end

end BinomialSeriesExpansion
end Desingularization.SemistableReduction.RegularModels.ChartExpansion
