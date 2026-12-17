import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PullbackCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationFromCoherence
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.DimensionFormula.FinitenessOfNormalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases MvPolynomial
universe u

variable {k K Ω : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω}

theorem fg_pullbackSubalgebra (hc : ∀ c : k, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω c) = vk c) (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω}
    (hBL : ∀ z ∈ B, z ∈ L) (hB : B.FG) : (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.pullbackSubalgebra (vk := vk) P B).FG := by
  classical
  obtain ⟨s, hs⟩ := hB
  refine ⟨s.image (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.partialInv P), ?_⟩
  have hsP : ∀ y ∈ s, P (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.partialInv P y) = y := fun y hy =>
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.apply_partialInv_of_exists_eq P ((hL y).1 (hBL y (hs ▸ Algebra.subset_adjoin hy)))
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    exact (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.mem_pullbackSubalgebra hc B).2 (by rw [hsP y hy, ← hs]; exact Algebra.subset_adjoin hy)
  · intro f hf
    have hf' : P f ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (s : Set Ω) := by
      rw [hs]; exact (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.mem_pullbackSubalgebra hc B).1 hf
    have key : ∀ z ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (s : Set Ω),
        ∃ g ∈ Algebra.adjoin vk.integer ((s.image (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.partialInv P) : Finset K) : Set K), P g = z := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        exact ⟨Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.partialInv P x, Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)), hsP x hx⟩
      | algebraMap r =>
        have hr : vk r.1 ≤ 1 := by rw [← hc]; exact r.2
        exact ⟨algebraMap vk.integer K ⟨r.1, hr⟩, Subalgebra.algebraMap_mem _ _, P.commutes r.1⟩
      | add x y _ _ hx hy =>
        obtain ⟨g, hg, rfl⟩ := hx
        obtain ⟨g', hg', rfl⟩ := hy
        exact ⟨g + g', add_mem hg hg', map_add _ _ _⟩
      | mul x y _ _ hx hy =>
        obtain ⟨g, hg, rfl⟩ := hx
        obtain ⟨g', hg', rfl⟩ := hy
        exact ⟨g * g', mul_mem hg hg', map_mul _ _ _⟩
    obtain ⟨g, hg, he⟩ := key _ hf'
    have hgf : g = f := (P : K →+* Ω).injective he
    rw [← hgf]
    exact hg

theorem isPoint_pullbackChartRing [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hc : ∀ c : k, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω c) = vk c)
    (hg : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω))) (hRF : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG vk) (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) (C' : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.pullbackChartRing (vk := vk) P C') := by
  obtain ⟨B, hB, hR⟩ := C'.aff
  have hBL := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.mem_field_of_isAffineModel hB
  have hBR := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.mem_ring_of_ring_eq_localizationAtCenter C' hR
  have hB0 : ∀ z ∈ B, P (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.partialInv P z) = z := fun z hz => Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.apply_partialInv_of_exists_eq P ((hL z).1 (hBL z hz))
  set B₀ : Subalgebra vk.integer K := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.pullbackSubalgebra P B with hB₀
  have hpB : ∀ z ∈ B, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.partialInv P z ∈ B₀ := fun z hz => by
    rw [hB₀, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.mem_pullbackSubalgebra hc, hB0 z hz]; exact hz
  have hFG : B₀.FG := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.fg_pullbackSubalgebra hc hL hBL hB.1
  have hFrac : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsFractionSubalgebra B₀ := by
    intro x
    obtain ⟨g, hg, h, hh, he⟩ := (hB.2.2 (P x)).1 ((hL _).2 ⟨x, rfl⟩)
    by_cases h0 : h = 0
    · refine ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, ?_⟩
      rw [h0, div_zero] at he
      rw [zero_div]
      exact (P : K →+* Ω).injective (by simpa using he)
    · refine ⟨Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.partialInv P g, hpB g hg, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.partialInv P h, hpB h hh, ?_, ?_⟩
      · intro hz
        apply h0
        rw [← hB0 h hh, hz, map_zero]
      · apply (P : K →+* Ω).injective
        simp only [AlgHom.coe_toRingHom, map_div₀, hB0 g hg, hB0 h hh]
        exact he
  have hA := ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.normalizationFinite_of_normalizationIsFG k (vk := vk) hRF) hFG hFrac).1
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization B₀, hA, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.2 ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    by_cases h1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (P x) = 1
    · exact Or.inl ((Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.isUnitIn_pullbackChartRing_iff hc C' hx).2 h1)
    · right
      have hlt : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (P x) < 1 := lt_of_le_of_ne (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.le_one_of_mem_ring C' _ ((Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.mem_pullbackChartRing hc C').1 hx)) h1
      refine (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.isUnitIn_pullbackChartRing_iff hc C' (sub_mem (one_mem _) hx)).2 ?_
      rw [map_sub, map_one]
      exact Valuation.map_one_sub_of_lt _ hlt
  · rw [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization, Algebra.adjoin_le_iff]
    intro x hx
    have hx' : IsIntegral B₀ x := hx
    have hN := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.chartRingsNormal (k := k) hg L C' (P x) ((hL _).2 ⟨x, rfl⟩)
    apply (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.mem_pullbackChartRing hc C').2
    apply hN
    let φ : B₀ →+* C'.R := RingHom.codRestrict (P.toRingHom.comp (algebraMap B₀ K)) C'.R.toSubsemiring
      (fun b => hBR _ ((Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.mem_pullbackSubalgebra hc B).1 b.2))
    exact IsIntegral.map_of_comp_eq φ P.toRingHom (by ext; rfl) hx'
  · intro x hx
    have hx' : P x ∈ (C'.R : Set Ω) := (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.mem_pullbackChartRing hc C').1 hx
    rw [hR] at hx'
    obtain ⟨g, hg, h, hh, h1, he⟩ := hx'
    have hsub : ∀ z ∈ B₀, z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization B₀ := fun z hz =>
      Algebra.subset_adjoin (isIntegral_algebraMap (R := B₀) (x := (⟨z, hz⟩ : B₀)))
    refine ⟨Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.partialInv P g, hsub _ (hpB g hg), Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.partialInv P h, hsub _ (hpB h hh), ?_, ?_⟩
    · have hm : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.partialInv P h ∈ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.pullbackChartRing (vk := vk) P C' := by
        rw [Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.mem_pullbackChartRing hc, hB0 h hh]; exact hBR h hh
      rw [Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.isUnitIn_pullbackChartRing_iff hc C' hm, hB0 h hh]
      exact h1
    · apply (P : K →+* Ω).injective
      simp only [AlgHom.coe_toRingHom, map_div₀, hB0 g hg, hB0 h hh]
      exact he
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart
