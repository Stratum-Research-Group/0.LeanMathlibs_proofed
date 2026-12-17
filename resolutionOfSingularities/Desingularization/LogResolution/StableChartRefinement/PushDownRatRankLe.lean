import Desingularization.LogResolution.StableChartRefinement.PushedChartConditions
import Desingularization.LogResolution.StableChartRefinement.ProductChartHenselization
import Desingularization.LogResolution.StableChartRefinement.ProductChartExistence
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
namespace ChartDynamics
namespace Specialization
namespace PushedChart
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem mem_of_mem_centerRing {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) : ∀ f ∈ C.R, f ∈ L :=
  fun _ hf => C.mem_of_mem_centerRing hf

theorem exists_normValuation_eq_of_mem_closure {L : IntermediateField k Ω} {z : Ω} (hz : z ∈ closure (L.toSubfield : Set Ω)) (h0 : z ≠ 0) :
    ∃ y ∈ L, y ≠ 0 ∧ normValuation Ω y = normValuation Ω z := by
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hz ‖z‖ (norm_pos_iff.2 h0)
  rw [dist_eq_norm, norm_sub_rev] at hd
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt hd)
  rw [sub_add_cancel, max_eq_right hd.le] at this
  exact ⟨y, hy, fun h => by rw [h, norm_zero] at this; exact h0 (norm_eq_zero.1 this.symm),
    NNReal.eq this⟩

theorem monomialValuesSpan_of_isSpecialisationAt (Z : GaussExtension Y) (j : Fin Z.m) (hj : Z.r j = Y.ru) (hZ : StandingAssumptions Z) {A₂ : Subalgebra k Ω}
    {C₂' : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} {A₂' : Subalgebra k Ω} (hA₂ : IsAffineModel κg (normValuation Ω) K A₂)
    (hC₂ : (X.C₂.R : Set Ω) = centerLocalization (normValuation Ω) A₂) (hP : IsProductChart Z A₂ C₂' A₂') {c} {ϑ} (hT : IsSpecialisationAt Z j c ϑ) :
    MonomialValuesSpan (normValuation Ω) ϑ.fieldRange C₂'.x := by
  obtain ⟨hB, hc, hΩ, hk, -⟩ := hZ
  have := hΩ; have := hk; have := hc
  obtain ⟨q, _, _, hk'⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  have hHenselValues : HenselianFunctionValuesMemHenselization k Ω := henselianFunctionValuesMemHenselization hB.normValuation_algebraMap_eq_one
  obtain ⟨hAff, -, -⟩ := isAffineModel_adjoinVars hB Z
  have hA : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ adjoinVars Z → f ≠ 0 →
      ∃ y ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b, y ≠ 0 ∧ normValuation Ω y = normValuation Ω (ϑ f) := by
    intro f hf h0
    have h := mapsIntoHenselizationOfProductChart_of_henselianFunctionValues hHenselValues Z j hj hB hc hΩ hk A₂ C₂' A₂' hA₂ hC₂ hP c ϑ hT f hf
    unfold localHenselization at h
    rw [Desingularization.LogResolution.ThickLocalUniformization.henselValues.localHenselizationOver_eq] at h
    refine exists_normValuation_eq_of_mem_closure (Desingularization.LogResolution.ThickLocalUniformization.henselValues.henselValues_subset_closure (Desingularization.LogResolution.ThickLocalUniformization.henselValues.isValuationLocal_centerSubring _ (fun _ => rfl) C₂'.R
      fun x hx => by exact_mod_cast C₂'.valuation_le_one hx).le _ (fun x hx => ?_) h) ((map_ne_zero ϑ).2 h0)
    obtain ⟨g, hg, h, hh, -, rfl⟩ := (Desingularization.LogResolution.ThickLocalUniformization.henselValues.mem_centerSubring_iff _ _ x).1 hx
    exact div_mem (C₂'.mem_of_mem_centerRing hg) (C₂'.mem_of_mem_centerRing hh)
  intro z hz h0
  obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 hz
  obtain ⟨g, hg, h, hh, hgh⟩ := (hAff.2.2 (y : Ω)).1 y.2
  have hy : y = ⟨g, hAff.le_toSubalgebra hg⟩ / ⟨h, hAff.le_toSubalgebra hh⟩ := Subtype.ext (by rw [hgh]; rfl)
  have hy0 : y ≠ 0 := (map_ne_zero ϑ).1 h0
  rw [hy] at hy0
  obtain ⟨hg0, hh0⟩ := div_ne_zero_iff.1 hy0
  obtain ⟨g', hg', hg0', eg⟩ := hA _ hg hg0
  obtain ⟨h', hh', hh0', eh⟩ := hA _ hh hh0
  obtain ⟨m, hm, α, hα⟩ := monomialValuesSpan_monomialCoords_of_algebraMap_mem_bot hk' C₂' (g' / h') (div_mem hg' hh') (div_ne_zero hg0' hh0')
  exact ⟨m, hm, α, by rw [← hα, hy, map_div₀, map_div₀, map_div₀, eg, eh]⟩

theorem pushDown_ratRank_le_ratRank : PushedRatRankLeRatRank (X := X) (Y := Y) := by
  intro Z j hj hZ A₂ C₂' A₂' hC2 c ϑ hT
  have hS := monomialValuesSpan_of_isSpecialisationAt Z j hj hZ hC2.1 hC2.2.1 hC2.2.2.1 hT
  rw [← C₂'.r_eq]
  exact csSup_le' fun m ⟨y, hy⟩ => le_of_monomialValuesSpan C₂'.valIndep.1 hS y hy

end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
