import Desingularization.SemistableReduction.StableCharts.FlowRadiusTightness
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace BoundedCoefficients
open Desingularization.SemistableReduction.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

noncomputable def truncatedSeriesScaled (A : FormalFlow L) {N : ℕ} (z' : L) (j : Fin N) (f : L) (E : ℕ) : MvPolynomial (Fin N) L :=
  ∑ i ∈ Finset.range E, MvPolynomial.monomial (Finsupp.single j i) (PowerSeries.coeff i (A.τ f) * z' ^ i)

theorem truncatedSeriesScaled_coeff (A : FormalFlow L) {N : ℕ} (z' : L) (j : Fin N) (f : L) {E e : ℕ} (he : e < E) :
    (truncatedSeriesScaled A z' j f E).coeff (Finsupp.single j e) = PowerSeries.coeff e (A.τ f) * z' ^ e := by
  classical
  unfold truncatedSeriesScaled
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    rw [if_neg]
    exact fun h => hb (Finsupp.single_injective j h)
  · intro h
    exact absurd (Finset.mem_range.mpr he) h

theorem eval₂_truncatedSeriesScaled (A : FormalFlow L) {N : ℕ} (z' : L) (j : Fin N) (f : L) (E : ℕ) (a : Fin N → Ω) :
    MvPolynomial.eval₂ (L.val : L →+* Ω) a (truncatedSeriesScaled A z' j f E) =
      ∑ i ∈ Finset.range E, A.coeff i f * ((z' : Ω) * a j) ^ i := by
  unfold truncatedSeriesScaled
  rw [MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_single_index (by simp)]
  simp [FormalFlow.coeff, powerSeriesCoeff, mul_pow]
  ring

variable [CompleteSpace Ω]

theorem nnnorm_coeff_mul_pow_le_of_isGaussTuple_mul (A : FormalFlow L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
    {t M r : ℝ≥0} (hr : r < 1) (hb : ‖(z' : Ω) * a j‖₊ ≤ t * r) {f : L} (hf : CoeffBounded A t M f) (e : ℕ) :
    ‖A.coeff e f‖₊ * ‖(z' : Ω)‖₊ ^ e ≤ ‖axisSeries A ((z' : Ω) * a j) f‖₊ := by
  have hs := hasSum_axisSeries A hf hb hr
  have ht := (continuous_nnnorm.tendsto _).comp hs.tendsto_sum_nat
  refine ge_of_tendsto ht ?_
  filter_upwards [Filter.eventually_gt_atTop e] with E hE
  have h := hG.2 (truncatedSeriesScaled A z' j f E) (Finsupp.single j e)
  rw [truncatedSeriesScaled_coeff A z' j f hE, eval₂_truncatedSeriesScaled] at h
  simpa [normValuation_apply, FormalFlow.coeff, powerSeriesCoeff, mul_pow] using h

end BoundedCoefficients
end Desingularization.SemistableReduction.FormalFlows

namespace Desingularization.SemistableReduction.FormalFlows
namespace BoundedCoefficients
open Desingularization.SemistableReduction.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

section
variable (A : FormalFlow L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
  (hz : ‖(z' : Ω)‖₊ ≤ A.radius)

include hG in
theorem nnnorm_mul_gaussTuple_eq : ‖(z' : Ω) * a j‖₊ = ‖(z' : Ω)‖₊ := by
  have : ‖a j‖₊ = 1 := hG.1 j
  rw [nnnorm_mul, this, mul_one]

include hz in
theorem nnnorm_lt_one : ‖(z' : Ω)‖₊ < 1 := hz.trans_lt ((radius_le_radiusBound A).trans_lt A.cap_lt)

include hG hz in
theorem nnnorm_mul_le_one_mul : ‖(z' : Ω) * a j‖₊ ≤ 1 * ‖(z' : Ω)‖₊ := by rw [nnnorm_mul_gaussTuple_eq hG, one_mul]

include hG hz in
theorem axisSeries_mul_of_mem_localSubalgebra {f g : L} (hf : (f : Ω) ∈ A.Sg) (hg : (g : Ω) ∈ A.Sg) :
    axisSeries A ((z' : Ω) * a j) (f * g) = axisSeries A ((z' : Ω) * a j) f * axisSeries A ((z' : Ω) * a j) g :=
  axisSeries_mul A (coeffBounded_of_mem_localSubalgebra A hf) (coeffBounded_of_mem_localSubalgebra A hg) (nnnorm_mul_le_one_mul A hG z' j hz) (nnnorm_lt_one A z' hz)

include hG hz in
theorem axisSeries_add_of_mem_localSubalgebra {f g : L} (hf : (f : Ω) ∈ A.Sg) (hg : (g : Ω) ∈ A.Sg) :
    axisSeries A ((z' : Ω) * a j) (f + g) = axisSeries A ((z' : Ω) * a j) f + axisSeries A ((z' : Ω) * a j) g :=
  axisSeries_add A (coeffBounded_of_mem_localSubalgebra A hf) (coeffBounded_of_mem_localSubalgebra A hg) (nnnorm_mul_le_one_mul A hG z' j hz) (nnnorm_lt_one A z' hz)

include hG hz in
theorem nnnorm_axisSeries_of_mem_localSubalgebra {f : L} (hf : (f : Ω) ∈ A.Sg) : ‖axisSeries A ((z' : Ω) * a j) f‖₊ = ‖(f : Ω)‖₊ := by
  refine le_antisymm ?_ ?_
  · refine nnnorm_le_of_hasSum (hasSum_axisSeries A (coeffBounded_of_mem_localSubalgebra A hf) (nnnorm_mul_le_one_mul A hG z' j hz) (nnnorm_lt_one A z' hz)) _ fun e => ?_
    rw [nnnorm_mul, nnnorm_pow, nnnorm_mul_gaussTuple_eq hG]
    exact isNormNonincreasingOnDisc_mono A (isNormNonincreasingOnDisc_radius A) hz f e
  · simpa [coeff_zero_eq_self] using nnnorm_coeff_mul_pow_le_of_isGaussTuple_mul A hG z' j (nnnorm_lt_one A z' hz) (nnnorm_mul_le_one_mul A hG z' j hz) (coeffBounded_of_mem_localSubalgebra A hf) 0

theorem exists_mul_eq_of_mem_localSubalgebra (f : L) : ∃ n d : L, (n : Ω) ∈ A.Sg ∧ (d : Ω) ∈ A.Sg ∧ (d : Ω) ≠ 0 ∧ f * d = n := by
  obtain ⟨B, hB, hS⟩ := A.Sg_aff
  have hBS : ∀ x ∈ B, x ∈ A.Sg := fun x hx => by
    have : x ∈ localizationSetAtCenter (normValuation Ω) B := mem_localizationAtCenter_of_mem hx
    rw [← hS] at this
    exact this
  obtain ⟨g, hg, h, hh, hfe⟩ := (hB.2.2 f).1 f.2
  by_cases h0 : h = 0
  · refine ⟨0, 1, by simp, by simp, by simp, ?_⟩
    ext
    simp [hfe, h0]
  · refine ⟨⟨g, IsAffineModel.le_toSubalgebra hB hg⟩, ⟨h, IsAffineModel.le_toSubalgebra hB hh⟩, hBS g hg, hBS h hh, h0, ?_⟩
    ext
    simp [hfe, h0]

end
end BoundedCoefficients
end Desingularization.SemistableReduction.FormalFlows
