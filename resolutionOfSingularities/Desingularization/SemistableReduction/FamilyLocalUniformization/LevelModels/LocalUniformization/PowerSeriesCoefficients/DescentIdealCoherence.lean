import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PrincipalAffineChart
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PowerSeriesCoefficients.HomogeneousProductSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts
open scoped Pointwise
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem descentIdealIsCoherent (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties vk) (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties vk) (hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties vk) (hIc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties vk) (hGr : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.GradedSubalgebraProperties vk)
    (hNF : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationFinite vk) (hNI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationGradingInvariant vk) (hMG : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsGradingByPowers vk) (hGL : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.InvariantChartComapIsChart vk) (hQU : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.QuotientOfWallLiesOverOpen vk) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DescentIdeals.DescentIdealIsCoherent vk := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ
  obtain ⟨hs, hUo, -⟩ := hQU A B i μ N M a b Ξ hc hM ha hb hΞ
  have hsI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf A.variety (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.wallQuotientIdeal A N M a b) := hs.1.1
  obtain ⟨G, hG, hG2⟩ := hMG A B i μ N hc
  have hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤ := by
    have := hc.gen; rwa [Set.range_const] at this
  have htr : Transcendental i.fieldRange μ := hc.indep.transcendental ()
  have hμ0 : μ ≠ 0 := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.mu_ne_zero_of_isCubeInOneVariable hc
  apply hI.loc
  intro R hR
  obtain ⟨D, f, g, hD, hRD, hDU, hf, hg, hcD, hDab⟩ := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.exists_isAffineChart_principal_of_mem_wallQuotientOpen hB hV hI hN hsI hUo ha.1.1 hb.1.1 hR
  have hc0 : g / f ≠ 0 := div_ne_zero hg hf
  set c := g / f with hcdef
  set w := μ ^ M * i c with hwdef
  have hic : i c ≠ 0 := (map_ne_zero i).2 hc0
  have hw0 : w ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ0) hic
  have hE : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.normalizedChart i D w μ) := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.isAffineChart_normalizedChart i D w μ hNF hD hgen
  have hwt : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HasWeight i μ (M : ℤ) w := ⟨c, by rw [zpow_natCast, mul_comm]⟩
  have hwt' : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HasWeight i μ (-(M : ℤ)) w⁻¹ := ⟨c⁻¹, by rw [hwdef, mul_inv, map_inv₀, zpow_neg, zpow_natCast, mul_comm]⟩
  have hEi : G.IsHomogeneousSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.normalizedChart i D w μ) := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.isHomogeneousSubalgebra_normalizedChart i D w μ hG hGr hNI hD hgen hwt hwt'
  have hwU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.normalizedChart i D w μ) w := ⟨Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.unit_mem_normalizedChart i D w μ, hw0, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.inv_unit_mem_normalizedChart i D w μ⟩
  obtain ⟨-, h2, -, h4⟩ := hGL A.K B.K i μ (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.normalizedChart i D w μ) M c htr hgen hM hE (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.isWeightInvariant_of_isHomogeneousSubalgebra hG hEi) hwU
  have hEc : ∀ y, i y ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.normalizedChart i D w μ → y ∈ D := fun y hy =>
    Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.mem_of_map_mem_normalizedChart i D w μ hB hD hM hc0 hcD rfl (h4 D) hy
  have hover := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.exists_dominates_of_mem_spec_normalizedChart hB hc hM hf hg hDU (fun R' h => (hDab R' h).1) (fun R' h => (hDab R' h).2) hE
  obtain ⟨S, hSfin, hSg, hSh, hS0, hSne⟩ := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.exists_finite_homogeneous_generators_pullback hI hG hG2 hΞ hE hEi hover
  obtain ⟨s0, hs0⟩ := hSne
  obtain ⟨d, hd0, hdD, hdI⟩ := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.exists_ne_zero_mem_integralClosureIdeal_pow hIc hB hG hc0 hμ0 hSg.1 hEc hs0 (hS0 s0 hs0) (hSh s0 hs0)
  set J : Set A.K := {d | d ∈ D ∧ i d ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.normalizedChart i D w μ) (S ^ M)} with hJdef
  have hIcl : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.normalizedChart i D w μ) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.normalizedChart i D w μ) (S ^ M)) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.normalizedChart i D w μ) (S ^ M) := hIc.span.1
  have hJspan : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span D J = J := by
    apply Set.Subset.antisymm
    · intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact hy
      | zero => exact ⟨zero_mem _, by rw [map_zero, ← hIcl]; exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.zero_mem_span⟩
      | add y z _ _ hy hz =>
        refine ⟨add_mem hy.1 hz.1, ?_⟩
        rw [map_add, ← hIcl]
        exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.add_mem_span (by rw [hIcl]; exact hy.2) (by rw [hIcl]; exact hz.2)
      | smul r y _ hy =>
        rw [Subalgebra.smul_def, smul_eq_mul]
        refine ⟨mul_mem r.2 hy.1, ?_⟩
        rw [map_mul, ← hIcl]
        exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.mul_mem_span (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.map_mem_normalizedChart i D w μ r.2) (by rw [hIcl]; exact hy.2)
    · exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.subset_span _ _
  have hJD : J ⊆ D := fun x hx => hx.1
  obtain ⟨H, hHf, hHE, hHh, hHeq⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts.exists_homogeneous_generators_integralClosureIdeal hB hI hIc (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.integralClosureIdealInvariant_of_axioms k hB hGr hI hN) hE hEi (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts.set_pow_finite hSfin M)
    (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.set_pow_subset hSg.1 M) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts.isHomogeneous_of_mem_set_pow hSh M) ⟨s0 ^ M, Set.pow_mem_pow hs0, pow_ne_zero _ (hS0 s0 hs0)⟩
  obtain ⟨T', hT'f, hT'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts.exists_finite_span_eq_preimage_span_homogeneous hB hI hG hEi (fun d hd => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.map_mem_normalizedChart i D w μ hd) hEc h2 hHf hHE hHh
  have hfg : ∃ T' : Set A.K, T'.Finite ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span D T' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span D J := ⟨T', hT'f, by rw [hT', hJspan, hJdef, hHeq]⟩
  obtain ⟨T, hTJ, hTf, hTspan⟩ := hB.fin_span hfg hJD
  have hT : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span D T = J := hTspan.trans hJspan
  have hTne : ∃ t ∈ T, t ≠ 0 := by
    by_contra hne
    push_neg at hne
    have hdT : d ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span D T := by rw [hT]; exact ⟨hdD, hdI⟩
    have hT0 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span D T ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span D {0} := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.span_mono (fun t ht => hne t ht)
    obtain ⟨r, -, hr⟩ := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.mem_span_singleton.1 (hT0 hdT)
    exact hd0 (by rw [hr, mul_zero])
  refine ⟨D, T, hD, hRD, hTf, ⟨hTJ.trans hJD, fun R' hR' => ?_⟩, hTne⟩
  exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.setOf_map_mem_valuations_eq_span hB hIc i (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback B.variety Ξ) M) (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DescentIdeals.wallValuationRings A B i μ M a b R') T hR'
    (fun d hd => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.map_mem_normalizedChart i D w μ hd) hEc (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.isNormal_normalizedChart i D w μ hB) (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.set_pow_subset hSg.1 M)
    (fun O => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.mem_wallValuationRings_iff hB hc hR' hf hg (hDab R' hR').1 (hDab R' hR').2 O)
    (fun O hO hEO => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.idealPow_pullback_eq_span_pow_of_isValuationSubalgebra hB hI hover hSg M hO hEO) hT

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies
