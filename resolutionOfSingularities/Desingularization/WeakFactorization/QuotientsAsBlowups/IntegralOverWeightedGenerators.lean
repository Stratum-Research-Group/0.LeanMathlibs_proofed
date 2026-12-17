import Desingularization.WeakFactorization.QuotientsAsBlowups.WeightedIntegrality.Generators
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.QuotientsAsBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization LaurentPolynomial

universe u

namespace WeightedIntegrality

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable {T0 : Subalgebra k K} {c : K} {s : ℤ} {N : ℕ}

theorem exists_laurent_of_mem_adjoin (F : GradedExtension k K L) (hN : 0 < N) (hc : c ≠ 0) (G : Set L)
    (hG : ∀ y ∈ G, ∃ δ a, y = F.embedding a * F.gradingElement ^ δ ∧ IntegralWithWeight T0 c s N δ a) :
    ∀ x ∈ Algebra.adjoin k G, ∃ p : K[T;T⁻¹], (∀ d, IntegralWithWeight T0 c s N d (p.coeff d)) ∧
      Desingularization.SemistableReduction.BallFamilies.LaurentEvaluation.laurentEval F.embedding F.gradingElement (parameter_ne_zero F) p = x := by
  classical
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨δ, a, rfl, ha⟩ := hG y hy
    refine ⟨AddMonoidAlgebra.single δ a, fun d => ?_, ?_⟩
    · by_cases hd : d = δ
      · subst hd
        rw [SemistableReduction.BallFamilies.LaurentEvaluation.coeff_single_self]
        exact ha
      · rw [SemistableReduction.BallFamilies.LaurentEvaluation.coeff_single_of_ne hd]
        exact integralWithWeight_zero hN d
    · rw [SemistableReduction.BallFamilies.LaurentEvaluation.laurentEval_single]
  | algebraMap r =>
    refine ⟨AddMonoidAlgebra.single 0 (algebraMap k K r), fun d => ?_, ?_⟩
    · by_cases hd : d = 0
      · subst hd
        rw [SemistableReduction.BallFamilies.LaurentEvaluation.coeff_single_self]
        exact integralWithWeight_algebraMap r
      · rw [SemistableReduction.BallFamilies.LaurentEvaluation.coeff_single_of_ne hd]
        exact integralWithWeight_zero hN d
    · rw [SemistableReduction.BallFamilies.LaurentEvaluation.laurentEval_single, zpow_zero, mul_one, AlgHom.commutes]
  | add x y _ _ ihx ihy =>
    obtain ⟨p, hp, rfl⟩ := ihx
    obtain ⟨q, hq, rfl⟩ := ihy
    refine ⟨p + q, fun d => ?_, map_add _ _ _⟩
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact integralWithWeight_add hN (hp d) (hq d)
  | mul x y _ _ ihx ihy =>
    obtain ⟨p, hp, rfl⟩ := ihx
    obtain ⟨q, hq, rfl⟩ := ihy
    refine ⟨p * q, fun d => ?_, map_mul _ _ _⟩
    rw [AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    refine integralWithWeight_sum hN _ _ fun i _ => integralWithWeight_sum hN _ _ fun j _ => ?_
    beta_reduce
    split_ifs with h
    · have hij := integralWithWeight_mul hc (hp i) (hq j)
      rwa [h] at hij
    · exact integralWithWeight_zero hN d

end WeightedIntegrality

open WeightedIntegrality in
theorem integral_over_weighted_generators {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L) :
    IntegralOverWeightedGenerators F := by
  classical
  unfold IntegralOverWeightedGenerators
  intro G T0 u s Nw hs hN hu hudeg hG t a ha hadeg
  have hμ := parameter_ne_zero F
  obtain ⟨c, rfl⟩ := (mem_deg_iff F).1 hudeg
  have hc : c ≠ 0 := by
    rintro rfl
    apply hu
    simp
  have hG' : ∀ y ∈ G, ∃ δ b, y = F.embedding b * F.gradingElement ^ δ ∧ IntegralWithWeight T0 c s Nw δ b := by
    intro y hy
    obtain ⟨δ, hδ, hdiv, h0, hp, hm⟩ := hG y hy
    obtain ⟨b, rfl⟩ := (mem_deg_iff F).1 hδ
    exact ⟨δ, b, rfl, integralWithWeight_of_generator F hs b δ hdiv h0 hp hm⟩
  obtain ⟨p, hp, hpa⟩ := exists_laurent_of_mem_adjoin F hN hc G hG' a ha
  obtain ⟨b, rfl⟩ := (mem_deg_iff F).1 hadeg
  have hpD : p = AddMonoidAlgebra.single (t * (s * (Nw : ℤ))) b := by
    apply SemistableReduction.BallFamilies.LaurentEvaluation.laurentEval_injective F.embedding F.gradingElement hμ F.transcendental
    rw [hpa, SemistableReduction.BallFamilies.LaurentEvaluation.laurentEval_single]
  have hb : IntegralWithWeight T0 c s Nw (t * (s * (Nw : ℤ))) b := by
    have hpb := hp (t * (s * (Nw : ℤ)))
    rwa [hpD, SemistableReduction.BallFamilies.LaurentEvaluation.coeff_single_self] at hpb
  refine ⟨b * c ^ (-t), ?_, ?_⟩
  · apply IsIntegral.of_pow hN
    unfold IntegralWithWeight at hb
    have hexp : -(t * (s * (Nw : ℤ)) * s) = -t * (Nw : ℤ) := by
      rcases hs with rfl | rfl <;> ring
    rw [hexp] at hb
    rwa [mul_pow, ← zpow_natCast (c ^ (-t)), ← zpow_mul]
  · have key : F.gradingElement ^ (t * (s * (Nw : ℤ))) * (F.gradingElement ^ (s * (Nw : ℤ))) ^ (-t) = 1 := by
      rw [← zpow_mul, ← zpow_add₀ hμ]
      ring_nf
      exact zpow_zero _
    rw [map_mul, map_zpow₀, mul_zpow]
    calc F.embedding b * F.embedding c ^ (-t)
        = F.embedding b * F.embedding c ^ (-t) *
            (F.gradingElement ^ (t * (s * (Nw : ℤ))) * (F.gradingElement ^ (s * (Nw : ℤ))) ^ (-t)) := by
          rw [key, mul_one]
      _ = _ := by ring

end Desingularization.WeakFactorization.QuotientsAsBlowups
