import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.GaussValuationCharts.MonomialMembership
open scoped NNReal
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.MonomialChartGaussValuation

theorem isIntegrallyClosed_monomialSubalgebra : IsNormalMonomialChart.{u} := by
  intro C L _ _ _ vC r κ π x z hπ hπ1 hind a ha b hb _ hint
  obtain ⟨α, hα, -, -⟩ := lift_comp_algebraMap vC π x z hπ hπ1 hind a ha
  obtain ⟨β, hβ, -, -⟩ := lift_comp_algebraMap vC π x z hπ hπ1 hind b hb
  have hψ : chartMap x z hind (α / β) = a / b := by rw [map_div₀, hα, hβ]
  rw [← hψ] at hint ⊢
  have hv : ∀ j, ParameterIndex vC κ π hπ j (α / β) ≤ 1 := fun j =>
    mem_integralClosure_iff_valuation_le_one (chartMap x z hind) (ParameterIndex vC κ π hπ j) (chartBaseMonomial vC r κ π x z)
      (fun b hb => by
        obtain ⟨β, e, n, _⟩ := lift_comp_algebraMap vC π x z hπ hπ1 hind b hb
        exact ⟨β, e, n j⟩) _ hint
  obtain ⟨n, γ, hγ, he⟩ := integralClosure_eq (chartMap x z hind) (chartBaseMonomial vC r κ π x z)
    (fun β => ∃ N : ℕ, ∃ d : (MvPolynomial (Fin r ⊕ κ) C),
      algebraMap (MvPolynomial (Fin r ⊕ κ) C) (FractionRing (MvPolynomial (Fin r ⊕ κ) C)) d =
        algebraMap (MvPolynomial (Fin r ⊕ κ) C) (FractionRing (MvPolynomial (Fin r ⊕ κ) C))
          (chartCoordinate C r κ) ^ N * β)
    (fun b hb => by
      obtain ⟨β, e, _, hd⟩ := lift_comp_algebraMap vC π x z hπ hπ1 hind b hb
      exact ⟨β, e, hd⟩) _ hint
  obtain ⟨M, hM⟩ := mul_mem_integralClosure (chartCoordinate C r κ) (α / β) n γ hγ he
  obtain ⟨h, hh⟩ := (IsIntegrallyClosed.isIntegral_iff (R := (MvPolynomial (Fin r ⊕ κ) C))
    (K := (FractionRing (MvPolynomial (Fin r ⊕ κ) C)))).mp hM
  exact monomial_mem vC π x z hπ hind _ M h hh hv

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.MonomialChartGaussValuation
