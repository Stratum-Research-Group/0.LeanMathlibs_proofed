import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.FormalFlows
import Desingularization.SemistableReduction.StableCharts.UnitBallSeries
import Desingularization.SemistableReduction.StableCharts.ChartHenselizationClosed
import Desingularization.SemistableReduction.StableCharts.ResidueProductChart
import Desingularization.SemistableReduction.StableCharts.StabilityInHenselization
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBasePointLifting
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization

section
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def TranslationPoleDivisibility : Prop := ∀ [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], LargeField k Ω →
  ∀ (L : IntermediateField k Ω) (N : ℕ) (a : Fin N → Ω) (A : FormalFlow L) (z : Ω) (j : Fin N) (Φ : IsometricFamily L a)
  (C : MonomialChart (normValuation Ω) L), IsGaussTuple (normValuation Ω) L.val a 1 → IsFormalFlowFamily A z j Φ → A.IsNormNonincreasingOnDisc ‖z‖₊ → StableAt C a Φ.g →
  (∃ A₀ : Subalgebra k Ω, IsAffineModel (normValuation Ω) L A₀ ∧ (A₀ : Set Ω) ⊆ A.Sg ∧ C.HasMonomialDenominatorsOver A₀) →
  (A.Sg : Set Ω) ⊆ C.R → z ∈ C.R → ‖z‖ < 1 →
  ∀ (n : L) (μ : Ω), (n : Ω) ∈ A.Sg → C.IsMonomial μ → μ ∈ C.R →
    Φ.g n / μ ∈ localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)) → ∀ e, z ^ e * A.coeff e n / μ ∈ C.R
end

namespace JetApproximation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem coeff_mem_of_convolution_mem_of_constantCoeff_one (R : Subalgebra k Ω) (F β ν : ℕ → Ω) (hβ0 : β 0 = 1) (hβ : ∀ e, β e ∈ R)
    (hν : ∀ e, ν e ∈ R) (h : ∀ e, ν e = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, F p.1 * β p.2) : ∀ e, F e ∈ R := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    have h1 := h e
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self, hβ0,
      mul_one] at h1
    have h2 : F e = ν e - ∑ i ∈ Finset.range e, F i * β (e - i) := by rw [h1]; ring
    rw [h2]
    exact sub_mem (hν e) (sum_mem fun i hi => mul_mem (ih i (Finset.mem_range.1 hi)) (hβ _))

theorem scaledCoeff_mul_div_mul_eq_sum_antidiagonal {L : IntermediateField k Ω} (A : FormalFlow L) (z m₁ m₂ : Ω) (f b : L) (e : ℕ) :
    z ^ e * A.coeff e (f * b) / (m₁ * m₂) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, (z ^ p.1 * A.coeff p.1 f / m₁) * (z ^ p.2 * A.coeff p.2 b / m₂) := by
  rw [ScaledCoeffsInChartIffBall.coeff_mul, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, pow_add]; ring

theorem zpow_mem_of_inv_mem (S : Subalgebra k Ω) {t : Ω} (ht : t ∈ S) (hti : t⁻¹ ∈ S) (m : ℤ) : t ^ m ∈ S := by
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem ht n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact pow_mem hti _

theorem ne_zero_of_isMonomial {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) {b : Ω} (hb : C.IsMonomial b) : b ≠ 0 := by
  obtain ⟨u, -, hu, m, rfl⟩ := hb
  refine mul_ne_zero (fun h0 => ?_) (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.valIndep.1 i))
  rw [h0, map_zero] at hu; exact zero_ne_one hu

theorem isMonomial_mul {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) {b b' : Ω} (hb : C.IsMonomial b)
    (hb' : C.IsMonomial b') : C.IsMonomial (b * b') := by
  obtain ⟨u, huR, hu, m, rfl⟩ := hb
  obtain ⟨u', huR', hu', m', rfl⟩ := hb'
  refine ⟨u * u', mul_mem huR huR', by rw [map_mul, hu, hu', one_mul], m + m', ?_⟩
  have : ∏ i, C.x i ^ (m + m') i = (∏ i, C.x i ^ m i) * ∏ i, C.x i ^ m' i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, zpow_add₀ (C.valIndep.1 i)]
  rw [this]; ring

theorem isMonomial_monomialCoordinates {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) (i : Fin C.r) : C.IsMonomial (C.x i) := by
  refine ⟨1, one_mem _, map_one _, fun l => if l = i then 1 else 0, ?_⟩
  rw [one_mul, Finset.prod_eq_single i (fun l _ hl => by simp [hl])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

end JetApproximation
end Desingularization.SemistableReduction.FormalFlows
