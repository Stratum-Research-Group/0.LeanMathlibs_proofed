import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PrincipalAffineCharts
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open scoped Pointwise
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem descentIdealIsCoherent (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hIc : IntegralClosureProperties k) (hGr : GradedSubalgebraProperties k)
    (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) (hMG : WeightGradingExists k) (hGL : InvariantChartDescends k) (hQU : QuotientOpenLiesOver k) : DescentIdeals.DescentIdealIsCoherent k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ
  obtain ⟨hs, hUo, -⟩ := hQU A B i μ N M a b Ξ hc hM ha hb hΞ
  have hsI : IsCoherentIdeal A.space (quotientCenterIdeal A N M a b) := hs.1.1
  obtain ⟨G, hG, hG2⟩ := hMG A B i μ N hc
  have hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤ := by
    have := hc.gen; rwa [Set.range_const] at this
  have htr : Transcendental i.fieldRange μ := hc.indep.transcendental ()
  have hμ0 : μ ≠ 0 := ne_zero_of_isCubeOneVariable hc
  apply hI.loc
  intro R hR
  obtain ⟨D, f, g, hD, hRD, hDU, hf, hg, hcD, hDab⟩ := exists_isAffineChart_principal_of_mem_quotientOpen hB hV hI hN hsI hUo ha.1.1 hb.1.1 hR
  have hc0 : g / f ≠ 0 := div_ne_zero hg hf
  set c := g / f with hcdef
  set w := μ ^ M * i c with hwdef
  have hic : i c ≠ 0 := (map_ne_zero i).2 hc0
  have hw0 : w ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ0) hic
  have hE : GlobalPresentations.IsAffineChart (normalizedAdjoinUnitAndElem i D w μ) := isAffineChart_normalizedAdjoinUnitAndElem i D w μ hNF hD hgen
  have hwt : HasWeight i μ (M : ℤ) w := ⟨c, by rw [zpow_natCast, mul_comm]⟩
  have hwt' : HasWeight i μ (-(M : ℤ)) w⁻¹ := ⟨c⁻¹, by rw [hwdef, mul_inv, map_inv₀, zpow_neg, zpow_natCast, mul_comm]⟩
  have hEi : G.IsGradedSubalgebra (normalizedAdjoinUnitAndElem i D w μ) := isInvariant_weight_normalizedAdjoin i D w μ hG hGr hNI hD hgen hwt hwt'
  have hwU : IsUnitIn (normalizedAdjoinUnitAndElem i D w μ) w := ⟨unit_mem_normalizedAdjoinUnitAndElem i D w μ, hw0, inv_unit_mem_normalizedAdjoinUnitAndElem i D w μ⟩
  obtain ⟨-, -, -, h4⟩ := hGL A.K B.K i μ (normalizedAdjoinUnitAndElem i D w μ) M c htr hgen hM hE (isWeightInvariant_of_isGradedSubalgebra hG hEi) hwU
  have hEc : ∀ y, i y ∈ normalizedAdjoinUnitAndElem i D w μ → y ∈ D := fun y hy =>
    mem_of_map_mem_normalizedAdjoinUnitAndElem i D w μ hB hD hM hc0 hcD rfl (h4 D) hy
  have hover := exists_dominates_of_mem_spec_normalizedAdjoinUnitAndElem hB hc hM hf hg hDU (fun R' h => (hDab R' h).1) (fun R' h => (hDab R' h).2) hE
  obtain ⟨S, -, hSg, hSh, hS0, hSne⟩ := exists_finite_homogeneous_isGeneratedOn_pullback hI hG hG2 hΞ hE hEi hover
  obtain ⟨s0, hs0⟩ := hSne
  obtain ⟨d, hd0, hdD, hdI⟩ := exists_ne_zero_map_mem_integralClosureIdeal_pow hIc hB hG hc0 hμ0 hSg.1 hEc hs0 (hS0 s0 hs0) (hSh s0 hs0)
  set J : Set A.K := {d | d ∈ D ∧ i d ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal (normalizedAdjoinUnitAndElem i D w μ) (S ^ M)} with hJdef
  have hIcl : spanIn (normalizedAdjoinUnitAndElem i D w μ) (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal (normalizedAdjoinUnitAndElem i D w μ) (S ^ M)) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal (normalizedAdjoinUnitAndElem i D w μ) (S ^ M) := hIc.span.1
  have hJspan : spanIn D J = J := by
    apply Set.Subset.antisymm
    · intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact hy
      | zero => exact ⟨zero_mem _, by rw [map_zero, ← hIcl]; exact zero_mem_spanIn⟩
      | add y z _ _ hy hz =>
        refine ⟨add_mem hy.1 hz.1, ?_⟩
        rw [map_add, ← hIcl]
        exact add_mem_spanIn (by rw [hIcl]; exact hy.2) (by rw [hIcl]; exact hz.2)
      | smul r y _ hy =>
        rw [Subalgebra.smul_def, smul_eq_mul]
        refine ⟨mul_mem r.2 hy.1, ?_⟩
        rw [map_mul, ← hIcl]
        exact mul_mem_spanIn (map_mem_normalizedAdjoinUnitAndElem i D w μ r.2) (by rw [hIcl]; exact hy.2)
    · exact subset_spanIn _ _
  have hJD : J ⊆ D := fun x hx => hx.1
  obtain ⟨T, hTJ, hTf, hTspan⟩ := hB.fin_span (hB.chart hD).1 hJD
  have hT : spanIn D T = J := hTspan.trans hJspan
  have hTne : ∃ t ∈ T, t ≠ 0 := by
    by_contra hne
    push_neg at hne
    have hdT : d ∈ spanIn D T := by rw [hT]; exact ⟨hdD, hdI⟩
    have hT0 : spanIn D T ⊆ spanIn D {0} := spanIn_mono (fun t ht => hne t ht)
    obtain ⟨r, -, hr⟩ := mem_spanIn_singleton.1 (hT0 hdT)
    exact hd0 (by rw [hr, mul_zero])
  refine ⟨D, T, hD, hRD, ⟨hTJ.trans hJD, fun R' hR' => ?_⟩, hTne⟩
  exact setOf_forall_mem_valuation_eq_spanIn hB hIc i (powIdeal (pullback B.space Ξ) M) (DescentIdeals.wallValuationRings A B i μ M a b R') T hR'
    (fun d hd => map_mem_normalizedAdjoinUnitAndElem i D w μ hd) hEc (isNormal_normalizedAdjoinUnitAndElem i D w μ hB) (pow_subset_of_subset hSg.1 M)
    (fun O => mem_wallValuationRings_iff hB hc hR' hf hg (hDab R' hR').1 (hDab R' hR').2 O)
    (fun O hO hEO => powIdeal_pullback_eq_spanIn_pow_of_isValuationSubalgebra hB hI hover hSg M hO hEO) hT

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
