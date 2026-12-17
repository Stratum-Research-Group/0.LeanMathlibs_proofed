import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.WeightedGaussValuation.SemistableSubalgebraMonomials
open scoped NNReal
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.WeightedGaussValuation

theorem isIntegrallyClosedSemistableSubalgebra : IsIntegrallyClosedSemistableSubalgebra.{u} := by
  intro C L _ _ _ vC r κ π x z hπ hπ1 hind a ha b hb _ hint
  obtain ⟨α, hα, -, -⟩ := exists_lift_of_mem_semistableSubalgebra vC π x z hπ hπ1 hind a ha
  obtain ⟨β, hβ, -, -⟩ := exists_lift_of_mem_semistableSubalgebra vC π x z hπ hπ1 hind b hb
  have hψ : fractionRingLiftAeval x z hind (α / β) = a / b := by rw [map_div₀, hα, hβ]
  rw [← hψ] at hint ⊢
  have hv : ∀ j, vertexValuationFractionRing vC κ π hπ j (α / β) ≤ 1 := fun j =>
    valuation_le_one_of_isIntegral_map (fractionRingLiftAeval x z hind) (vertexValuationFractionRing vC κ π hπ j) (semistableSubalgebra vC r κ π x z)
      (fun b hb => by
        obtain ⟨β, e, n, _⟩ := exists_lift_of_mem_semistableSubalgebra vC π x z hπ hπ1 hind b hb
        exact ⟨β, e, n j⟩) _ hint
  obtain ⟨n, γ, hγ, he⟩ := exists_monic_relation_of_isIntegral_map (fractionRingLiftAeval x z hind) (semistableSubalgebra vC r κ π x z)
    (fun β => ∃ N : ℕ, ∃ d : (MvPolynomial (Fin r ⊕ κ) C),
      algebraMap (MvPolynomial (Fin r ⊕ κ) C) (FractionRing (MvPolynomial (Fin r ⊕ κ) C)) d =
        algebraMap (MvPolynomial (Fin r ⊕ κ) C) (FractionRing (MvPolynomial (Fin r ⊕ κ) C))
          (prodX C r κ) ^ N * β)
    (fun b hb => by
      obtain ⟨β, e, _, hd⟩ := exists_lift_of_mem_semistableSubalgebra vC π x z hπ hπ1 hind b hb
      exact ⟨β, e, hd⟩) _ hint
  obtain ⟨M, hM⟩ := exists_isIntegral_pow_mul_of_monic_relation (prodX C r κ) (α / β) n γ hγ he
  obtain ⟨h, hh⟩ := (IsIntegrallyClosed.isIntegral_iff (R := (MvPolynomial (Fin r ⊕ κ) C))
    (K := (FractionRing (MvPolynomial (Fin r ⊕ κ) C)))).mp hM
  exact fractionRingLiftAeval_mem_semistableSubalgebra vC π x z hπ hind _ M h hh hv

end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.WeightedGaussValuation
