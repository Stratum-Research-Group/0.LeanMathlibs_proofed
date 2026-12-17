import Desingularization.SemistableReduction.StableCharts.HenselianPresentationOfGaussTuple
import Desingularization.SemistableReduction.ChartsOfValuations.LocalizationAtCenter
open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace HenselianPresentation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {A : FormalFlow L} {z' : L} [CompleteSpace Ω]

theorem hasHenselianPresentation_div (H : RadiusHypotheses A z') {p q : L} (hp : HasHenselianPresentation H p) (hq : HasHenselianPresentation H q) : HasHenselianPresentation H (p / q) := by
  obtain ⟨c1, hc1, g1, hg1, hv1⟩ := hp
  obtain ⟨c2, hc2, g2, hg2, hv2⟩ := hq
  refine ⟨c1 * EquivariantActions.ActionExtension.invOfValuationEqOne c2 hc2, ?_, fun π => g1 π * (g2 π)⁻¹, ?_, fun P s hP hs => ?_⟩
  · rw [MulMemClass.coe_mul, map_mul, hc1, one_mul]
    change Desingularization.restrict (normValuation Ω) L ((c2 : L)⁻¹) = 1
    rw [map_inv₀, hc2, inv_one]
  · have hi := Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_inv hg2 (u := MvPolynomial.C (EquivariantActions.ActionExtension.invOfValuationEqOne c2 hc2)) (by
      rw [← map_mul, EquivariantActions.ActionExtension.invOfValuationEqOne_mul, map_one, sub_self]; exact Ideal.zero_mem _)
    have hm := Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_mul hg1 hi
    rwa [← map_mul] at hm
  · rw [map_div₀, hv1 P s hP hs, hv2 P s hP hs, map_div₀, mul_div_mul_comm, div_eq_mul_inv (g1 _)]

theorem hasHenselianPresentation_of_ne_zero (H : RadiusHypotheses A z') (hk : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) {sg : Fin 1 → Ω}
    (hsg : IsGaussTuple (normValuation Ω) L.val sg 1) {f : L} (hf : f ≠ 0) : HasHenselianPresentation H f := by
  obtain ⟨hp, hq, hq0, hfe⟩ := memCoordinateRing_repr_and_eq_div A f
  have hp0 : reprNumerator A f ≠ 0 := by
    intro h
    rw [h, zero_div] at hfe
    exact hf hfe
  have e := hasHenselianPresentation_div H (hasHenselianPresentation_of_isGaussTuple H hk hsg hp hp0) (hasHenselianPresentation_of_isGaussTuple H hk hsg hq hq0)
  rw [← hfe] at e
  exact e

end HenselianPresentation

open Desingularization.SemistableReduction.FormalFlows.HenselianPresentation in
theorem existsLetterOfCoordinateFamilyNotTight (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    ExistsLetterOfCoordinateFamilyNotTight k Ω := by
  intro _ _ _ hB L A N a z' j Φ hGa hax hfix _ hnt
  have H : RadiusHypotheses A z' := radiusHypotheses_of_not_isTight hGa hax hfix hnt
  have hk : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1 := fun c => by
    by_cases hc : c = 0
    · rw [hc, map_zero, norm_zero]; exact zero_le_one
    · exact (hB.triv c hc).le
  have htr : Algebra.trdeg k L < Cardinal.aleph0 := by
    obtain ⟨B, hB', -⟩ := A.Sg_aff
    have : Algebra.EssFiniteType k L := IsAffineModel.essFiniteType hB'
    exact trdeg_lt_aleph0 k _
  obtain ⟨sg, hsg⟩ := hB.gauss L htr 1 (fun _ => 1) (fun _ => one_pos)
  refine ⟨⟨fun P s => pointAction H P s, fun f hf => hasHenselianPresentation_of_ne_zero H hk hsg hf⟩,
    ⟨isGradedTrivial_of_isFormalFlowFamily H hGa hax, fun P s hP hs f hf => norm_pointAction_sub_lt H hP hs hf,
      fun a' Q Q' hQ hM => eq_pointAction_of_moves H hGa hax a' Q Q' hQ hM⟩, fun P s hP hs f hf => hasSum_pointAction H hP hs hf⟩

end Desingularization.SemistableReduction.FormalFlows
