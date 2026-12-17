import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PolynomialGaussNormAttained
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormGenericPoint

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem existsGenericPoint_of_supEqGaussNorm (V : PerfectCompleteValuation p O) (n : ℕ) (hS : SupEqGaussNorm V n) (hN : UntiltNormIsValuation V)
    (hE : ExistsBallPoint V n) (hU : BallPointUnique V n) (hP : PolynomialGaussNormLeSup V n) (hD : IsDistinguishedSubTeichmuller V) :
    ExistsGenericPoint V n := by
  intro π₀ ρ h ι fs hπ hρ hρ1 hcard
  have hg := fun i => exists_polynomial_untiltNorm_eq_gaussNorm V hS hN hE hU hP hD π₀ ρ h (fs i) hπ hρ hρ1
  choose g hg1 hg2 using hg
  obtain ⟨β, hβ⟩ := exists_forall_valuation_eval_eq_one V g hg1 hcard
  have hle : ∀ j, V.v (ρ * β j) ≤ V.v ρ := fun j => by
    rw [map_mul]
    exact mul_le_of_le_one_right zero_le (V.le_one _)
  obtain ⟨ψ, hψ⟩ := hE (fun j => ρ * β j) fun j => lt_of_le_of_lt (hle j) hρ1
  exact ⟨fun j => ρ * β j, ψ, hψ, Finset.sup_le fun j _ => hle j,
    fun i => hg2 i β ψ (hβ i) hψ⟩

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
