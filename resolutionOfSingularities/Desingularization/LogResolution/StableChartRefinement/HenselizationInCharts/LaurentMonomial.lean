import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.CoefficientNormBound
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_eq_sum_mul_of_isNoetherianRing {R : Type*} [CommRing R] [IsNoetherianRing R] (g : ℕ → R) :
    ∃ E : ℕ, ∀ e, ∃ r : Fin (E + 1) → R, g e = ∑ j, r j * g j := by
  let J : ℕ →o Ideal R :=
    ⟨fun E => Ideal.span (Set.range (fun j : Fin (E + 1) => g j)), fun E E' h => by
      apply Ideal.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨Fin.castLE (by omega) j, rfl⟩⟩
  obtain ⟨E, hE⟩ := (monotone_stabilizes_iff_noetherian (R := R) (M := R)).2 inferInstance J
  refine ⟨E, fun e => ?_⟩
  have hmem : g e ∈ J (max e E) := Ideal.subset_span ⟨⟨e, by omega⟩, rfl⟩
  rw [← hE (max e E) (le_max_right _ _)] at hmem
  obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  exact ⟨r, hr.symm⟩

variable {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L)

theorem exists_eq_unit_mul_laurentMonomial_of_isMonomial {d : Ω} (hd : C.IsMonomial d) :
    ∃ (u : Ω) (a : Fin C.r → ℤ), u ∈ C.R ∧ u⁻¹ ∈ C.R ∧ ‖u‖ = 1 ∧ d = u * laurentMonomial C.x a := by
  obtain ⟨u, hu, hw, a, rfl⟩ := hd
  refine ⟨u, a, hu, ?_, ?_, rfl⟩
  · refine (ValuationChart.isMonomial_of_valuation_eq_one C hu hw).inv.mem_centerRing_of_valuation_eq_one ?_
    rw [map_inv₀, hw, inv_one]
  · have : ‖u‖₊ = 1 := hw
    rw [← coe_nnnorm, this, NNReal.coe_one]

theorem laurentMonomial_add (a b : Fin C.r → ℤ) : laurentMonomial C.x (a + b) = laurentMonomial C.x a * laurentMonomial C.x b := by
  unfold laurentMonomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Pi.add_apply, zpow_add₀ (C.valIndep.1 i)]

theorem laurentMonomial_ne_zero (a : Fin C.r → ℤ) : laurentMonomial C.x a ≠ 0 := by
  unfold laurentMonomial
  exact Finset.prod_ne_zero_iff.2 (fun i _ => zpow_ne_zero _ (C.valIndep.1 i))

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows
