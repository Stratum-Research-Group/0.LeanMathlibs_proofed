import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ContractionFlows.OrthoPBasisRepresentation
import Desingularization.LogResolution.ContractionFlows.PowVariableCoordinateChange
open scoped NNReal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows

theorem thickOfPowMem_of_existsOrthoPBasisOfThick {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hopb : ExistsOrthoPBasisOfThick k p) : ThickOfPowMem k p := by
  intro K _ _ v hfin hthick M a hM
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨n, τ, hτ, -⟩ := hopb K v hfin hthick 2 one_lt_two
  obtain ⟨ι, _, m, C, hrep⟩ := SubstitutionInverseLimit.exists_bounded_pow_representation_of_isOrthoPBasis v hτ (a + 1)
  intro D
  obtain ⟨C', hC'⟩ := SubstitutionInverseLimit.exists_valuation_derivation_le_of_pow_mem v M a hM m C hrep D
  exact ⟨C', fun g => by simpa using hC' g⟩

theorem existsPthRootChart {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    ExistsPthRootChart k p := by
  intro P _ _ _ hB σ _ _ f i hf hκ hpd
  have : IsAlgClosed P := hB.ac
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hrt : ∀ x : P, (fun y => Classical.choose (IsAlgClosed.exists_pow_nat_eq y hp)) x ^ p = x :=
    fun x => Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq x hp)
  have hnat : ∀ n : ℕ, ¬ p ∣ n → ‖(n : P)‖ = 1 := by
    intro n hn
    rw [← map_natCast (algebraMap k P)]
    exact hB.triv _ (fun h => hn ((CharP.cast_eq_zero_iff k p n).1 h))
  exact SubstitutionInverseLimit.exists_coordinate_change_pow_eq_subst _ hrt hnat f i hf hκ hpd

end Desingularization.LogResolution.ArtinSchreierFlows
