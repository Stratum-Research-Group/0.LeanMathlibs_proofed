import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.StableChartRefinement.DominatingCharts
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace DominatingCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem map_henselizationOver_subset [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (hl : IsUniformlyNearId κg j)
    (F L : IntermediateField k Ω) (hF : IsSmallFiniteTypeOverGround κg F) (hL : ∀ c ∈ κg, c ∈ L)
    (hFL : ∀ x ∈ F, j x ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) L) {x : Ω}
    (hx : x ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) F) : j x ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) L :=
  RelativeHenselization.mem_henselizationOver_of_isUniformlyNearId hF hL j hj hl hFL x hx

theorem apply_mem_henselizationOver_of_mem_adjoinTuple [CompleteSpace Ω] (j : Ω ≃ₐ[k] Ω) (K L : IntermediateField k Ω) {N : ℕ}
    (a : Fin N → Ω) (hK : ∀ f ∈ K, j f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) L) (ha : ∀ i, j (a i) ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) L) :
    ∀ x ∈ adjoinTuple K a, j x ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) L :=
  RelativeHenselization.apply_mem_henselizationOver_of_generators j _ hK (by rintro _ ⟨i, rfl⟩; exact ha i)

theorem coeff_killCompl {σ τ R : Type*} [CommSemiring R] {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial τ R) (d : σ →₀ ℕ) : (killCompl hf P).coeff d = P.coeff (d.mapDomain f) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs : ↑s.support ⊆ Set.range f
    · rw [killCompl_monomial_eq_monomial_comapDomain_of_subset hf c hs, coeff_monomial, coeff_monomial]
      have key : s.comapDomain f hf.injOn = d ↔ s = d.mapDomain f := by
        constructor
        · rintro rfl; exact (Finsupp.mapDomain_comapDomain f hf s hs).symm
        · rintro rfl; exact Finsupp.comapDomain_mapDomain f hf d
      by_cases h : s = d.mapDomain f
      · rw [if_pos (key.2 h), if_pos h]
      · rw [if_neg (mt key.1 h), if_neg h]
    · rw [killCompl_monomial_eq_zero_of_not_subset hf c hs, MvPolynomial.coeff_zero_apply, coeff_monomial, if_neg]
      rintro rfl
      apply hs
      intro x hx
      have := Finsupp.mapDomain_support hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 this
      exact ⟨y, rfl⟩
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add_apply, MvPolynomial.coeff_add_apply, hp, hq]

end DominatingCharts
end Desingularization.LogResolution.PushedBall
