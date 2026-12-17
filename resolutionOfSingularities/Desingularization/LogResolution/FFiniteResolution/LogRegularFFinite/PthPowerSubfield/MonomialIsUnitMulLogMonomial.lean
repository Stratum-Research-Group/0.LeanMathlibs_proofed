import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TaylorCoeffsInSpan
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.MonomialFormTaylor
universe u

theorem monomialIsUnitMulLogMonomial_of_taylorStableIdealIsMonomial (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : Desingularization.LogResolution.BirationalAlgebra.LocalizationAxioms k) (hTP : TaylorMapExistsUnique k)
    (hML : TaylorStableIdealIsMonomial k) : MonomialIsUnitMulLogMonomial k := by
  intro K _ _ π R hpt C m hm
  obtain ⟨τ, h0, hτ, -⟩ := (hTP K π R hpt C).1 1
  have hR := coeffsIn_taylorMap_of_mem hTP hpt C τ h0 hτ
  have hcm := coeffsIn_spanIn_taylor_of_mem_monomials hB hpt C τ h0 hτ hR hm
  have hI : ∀ f ∈ Desingularization.LogRegularModels.spanIn R {m}, CoeffsIn (Desingularization.LogRegularModels.spanIn R {m}) (τ f) :=
    coeffsIn_spanIn_of_forall_mem τ.toRingHom hR (T := {m}) (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hcm)
  have hSpanSubsetRing : Desingularization.LogRegularModels.spanIn R {m} ⊆ R := fun f hf => MonomialForms.mem_of_mem_spanIn (Set.singleton_subset_iff.2 hm.1) hf
  have hgen := hML K π R hpt C τ (Desingularization.LogRegularModels.spanIn R {m}) h0 hτ hSpanSubsetRing (MonomialForms.spanIn_spanIn R {m}) hI
  have hmS : m ∈ Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R {m} ∩ {x | ∃ a ∈ C.Q, x = laurentMonomial C.e a}) := by
    rw [← hgen]
    exact MonomialForms.mem_spanIn_singleton_self R m
  obtain ⟨s, ⟨-, a, ha, rfl⟩, hu⟩ := exists_mem_isUnitIn_div_of_mem_spanIn C hm.2.1 Set.inter_subset_left hmS
  exact ⟨a, ha, hu⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
