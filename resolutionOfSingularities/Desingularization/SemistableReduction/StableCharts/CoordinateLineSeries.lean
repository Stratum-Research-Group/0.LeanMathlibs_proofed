import Desingularization.SemistableReduction.StableCharts.CoefficientBoundedSeries
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace BoundedCoefficients
open Desingularization.SemistableReduction.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

noncomputable def axisSeries (A : FormalFlow L) (β : Ω) (f : L) : Ω := ∑' e, A.coeff e f * β ^ e

theorem nnnorm_coeff_mul_pow_le (A : FormalFlow L) {t M r : ℝ≥0} {β : Ω} {f : L} (hf : CoeffBounded A t M f) (hb : ‖β‖₊ ≤ t * r)
    (e : ℕ) : ‖A.coeff e f * β ^ e‖₊ ≤ M * r ^ e := by
  rw [nnnorm_mul, nnnorm_pow]
  calc ‖A.coeff e f‖₊ * ‖β‖₊ ^ e ≤ ‖A.coeff e f‖₊ * (t * r) ^ e := by gcongr
    _ = (‖A.coeff e f‖₊ * t ^ e) * r ^ e := by ring
    _ ≤ M * r ^ e := by gcongr; exact hf e

theorem summable_norm_coeff_mul_pow (A : FormalFlow L) {t M r : ℝ≥0} {β : Ω} {f : L} (hf : CoeffBounded A t M f)
    (hb : ‖β‖₊ ≤ t * r) (hr : r < 1) : Summable (fun e => ‖A.coeff e f * β ^ e‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun e => ?_)
    ((summable_geometric_of_lt_one r.2 (by exact_mod_cast hr)).mul_left (M : ℝ))
  have := nnnorm_coeff_mul_pow_le A hf hb e
  rw [← NNReal.coe_le_coe] at this
  simpa using this

variable [CompleteSpace Ω]

theorem hasSum_axisSeries (A : FormalFlow L) {t M r : ℝ≥0} {β : Ω} {f : L} (hf : CoeffBounded A t M f)
    (hb : ‖β‖₊ ≤ t * r) (hr : r < 1) : HasSum (fun e => A.coeff e f * β ^ e) (axisSeries A β f) :=
  (summable_norm_coeff_mul_pow A hf hb hr).of_norm.hasSum

theorem axisSeries_add (A : FormalFlow L) {t M r : ℝ≥0} {β : Ω} {f g : L} (hf : CoeffBounded A t M f) (hg : CoeffBounded A t M g)
    (hb : ‖β‖₊ ≤ t * r) (hr : r < 1) : axisSeries A β (f + g) = axisSeries A β f + axisSeries A β g := by
  have := (hasSum_axisSeries A hf hb hr).add (hasSum_axisSeries A hg hb hr)
  simp only [← add_mul, ← coeff_add] at this
  exact this.tsum_eq

theorem axisSeries_mul (A : FormalFlow L) {t M₁ M₂ r : ℝ≥0} {β : Ω} {f g : L} (hf : CoeffBounded A t M₁ f) (hg : CoeffBounded A t M₂ g)
    (hb : ‖β‖₊ ≤ t * r) (hr : r < 1) : axisSeries A β (f * g) = axisSeries A β f * axisSeries A β g := by
  unfold axisSeries
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_coeff_mul_pow A hf hb hr)
    (summable_norm_coeff_mul_pow A hg hb hr)]
  congr 1; ext e
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, pow_add]; ring

theorem axisSeries_algebraMap (A : FormalFlow L) (β : Ω) (c : k) : axisSeries A β (algebraMap k L c) = algebraMap k Ω c := by
  unfold axisSeries
  rw [tsum_eq_single 0]
  · simp [coeff_algebraMap]
  · intro e he; simp [coeff_algebraMap, he]

theorem nnnorm_axisSeries_sub_le (A : FormalFlow L) {t M r : ℝ≥0} {β : Ω} {f : L} (hf : CoeffBounded A t M f)
    (hb : ‖β‖₊ ≤ t * r) (hr : r < 1) : ‖axisSeries A β f - f‖₊ ≤ M * r := by
  have hs := hasSum_axisSeries A hf hb hr
  have h1 : HasSum (fun e => A.coeff (e + 1) f * β ^ (e + 1)) (axisSeries A β f - f) := by
    have := (hasSum_nat_add_iff' 1).mpr hs
    simpa [coeff_zero_eq_self] using this
  refine nnnorm_le_of_hasSum h1 _ fun e => (nnnorm_coeff_mul_pow_le A hf hb (e + 1)).trans ?_
  gcongr
  exact pow_le_of_le_one zero_le hr.le (Nat.succ_ne_zero e)

end BoundedCoefficients
end Desingularization.SemistableReduction.FormalFlows

namespace Desingularization.SemistableReduction.FormalFlows
namespace BoundedCoefficients
open Desingularization.SemistableReduction.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

noncomputable def axisSeriesAlgHom (A : FormalFlow L) (S : Subalgebra k Ω) (hS : S ≤ L.toSubalgebra) (t r : ℝ≥0) (β : Ω)
    (hb : ‖β‖₊ ≤ t * r) (hr : r < 1) (hB : ∀ f : S, CoeffBounded A t 1 ⟨f, hS f.2⟩) : S →ₐ[k] Ω where
  toFun f := axisSeries A β ⟨f, hS f.2⟩
  map_one' := by
    have h : (⟨((1 : S) : Ω), hS (1 : S).2⟩ : L) = algebraMap k L 1 := by ext; simp
    show axisSeries A β _ = 1
    rw [h, axisSeries_algebraMap, map_one]
  map_mul' f g := by
    have h : (⟨((f * g : S) : Ω), hS (f * g).2⟩ : L) = ⟨f, hS f.2⟩ * ⟨g, hS g.2⟩ := by ext; simp
    simp only [h]
    exact axisSeries_mul A (hB f) (hB g) hb hr
  map_zero' := by
    have h : (⟨((0 : S) : Ω), hS (0 : S).2⟩ : L) = algebraMap k L 0 := by ext; simp
    show axisSeries A β _ = 0
    rw [h, axisSeries_algebraMap, map_zero]
  map_add' f g := by
    have h : (⟨((f + g : S) : Ω), hS (f + g).2⟩ : L) = ⟨f, hS f.2⟩ + ⟨g, hS g.2⟩ := by ext; simp
    simp only [h]
    exact axisSeries_add A (hB f) (hB g) hb hr
  commutes' c := by
    have h : (⟨((algebraMap k S c : S) : Ω), hS (algebraMap k S c).2⟩ : L) = algebraMap k L c := by
      ext; simp
    simp only [h, axisSeries_algebraMap]

theorem axisSeriesAlgHom_apply (A : FormalFlow L) (S : Subalgebra k Ω) (hS : S ≤ L.toSubalgebra) (t r : ℝ≥0) (β : Ω)
    (hb : ‖β‖₊ ≤ t * r) (hr : r < 1) (hB : ∀ f : S, CoeffBounded A t 1 ⟨f, hS f.2⟩) (f : S) :
    axisSeriesAlgHom A S hS t r β hb hr hB f = axisSeries A β ⟨f, hS f.2⟩ := rfl

end BoundedCoefficients
end Desingularization.SemistableReduction.FormalFlows
