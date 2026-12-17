import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuedFieldExtensions.NormNatCast
import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.IterateRepresentation
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.RootChart
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting

theorem exists_thickeningSubst {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hopb : ExistsAdaptedBasis k p) : ThickSubset k p := by
  intro K _ _ v hfin hthick M a hM
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨n, τ, hτ, -⟩ := hopb K v hfin hthick 2 one_lt_two
  obtain ⟨ι, _, m, C, hrep⟩ := ThickeningInverse.iterate_repr v hτ (a + 1)
  intro D
  obtain ⟨C', hC'⟩ := ThickeningInverse.derivative_bound v M a hM m C hrep D
  exact ⟨C', fun g => by simpa using hC' g⟩

theorem exists_rootChart {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    RootChart k p := by
  intro P _ _ _ hB σ _ _ f i hf hκ hpd
  have : IsAlgClosed P := hB.ac
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hrt : ∀ x : P, (fun y => Classical.choose (IsAlgClosed.exists_pow_nat_eq y hp)) x ^ p = x :=
    fun x => Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq x hp)
  have hnat : ∀ n : ℕ, ¬ p ∣ n → ‖(n : P)‖ = 1 := by
    intro n hn
    exact Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ValuedExtension.norm_natCast_of_not_dvd p hn
  exact ThickeningInverse.rootChart_spec _ hrt hnat f i hf hκ hpd

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
