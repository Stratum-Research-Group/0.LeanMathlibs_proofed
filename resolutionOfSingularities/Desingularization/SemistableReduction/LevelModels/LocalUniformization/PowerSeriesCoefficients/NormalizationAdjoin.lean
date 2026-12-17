import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LaurentEvaluation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WeightGenerators
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization LaurentPolynomial
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_normalization_iff {L : Type u} [Field L] [Algebra k L] {A : Subalgebra vk.integer L} {x : L} :
    x ∈ GlobalPrincipalization.normalization A ↔ IsIntegral A x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap vk.integer A r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

theorem exists_pow_mul_eq_eval₂_of_mem_adjoin (i : K →ₐ[k] K') (C : Subalgebra vk.integer K) (u : K') (hu : u ≠ 0) {x : K'}
    (hx : x ∈ Algebra.adjoin vk.integer (i '' (C : Set K) ∪ {u, u⁻¹})) :
    ∃ N : ℕ, ∃ q : Polynomial C, u ^ N * x = q.eval₂ (i.toRingHom.comp C.val.toRingHom) u := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | hx
    · exact ⟨0, Polynomial.C ⟨a, ha⟩, by simp⟩
    · rcases hx with rfl | hx
      · exact ⟨0, Polynomial.X, by simp⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨1, 1, by simp [hu]⟩
  | algebraMap r => exact ⟨0, Polynomial.C (algebraMap vk.integer C r), by simp⟩
  | add x y _ _ a b =>
    obtain ⟨N, q, hq⟩ := a
    obtain ⟨N', q', hq'⟩ := b
    refine ⟨N + N', Polynomial.X ^ N' * q + Polynomial.X ^ N * q', ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, ← hq, ← hq']
    simp only [Polynomial.eval₂_X_pow]
    ring
  | mul x y _ _ a b =>
    obtain ⟨N, q, hq⟩ := a
    obtain ⟨N', q', hq'⟩ := b
    refine ⟨N + N', q * q', ?_⟩
    rw [Polynomial.eval₂_mul, ← hq, ← hq']
    ring

theorem pow_mul_algHom_zpow (i : K →ₐ[k] K') (μ : K') (M : ℕ) (c : K) (z : ℤ) :
    (μ ^ M * i c) ^ z = i (c ^ z) * μ ^ ((M : ℤ) * z) := by
  rw [mul_zpow, ← zpow_natCast μ M, ← zpow_mul, map_zpow₀, mul_comm]

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WeightGenerators
