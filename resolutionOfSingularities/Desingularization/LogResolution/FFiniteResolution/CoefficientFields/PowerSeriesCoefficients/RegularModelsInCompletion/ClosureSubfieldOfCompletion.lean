import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RegularModelsInCompletion.RegularModelOfPSpanningMultiplier
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CompletionInClosure

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω)

theorem exists_pow_lt_of_lt_one {c ε : ℝ≥0} (hc : c < 1) (hε : 0 < ε) : ∃ j : ℕ, c ^ j < ε := by
  have h := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc
  exact (h.eventually (gt_mem_nhds hε)).exists

theorem mem_closureSubfield_of_mem_adicCompletion (hw : ∀ y : R, w (y : Ω) ≤ 1) (L : Set Ω) (hL : ∀ a ∈ L, ∀ b ∈ L, a / b ∈ L)
    {r : ℕ} (x : Fin r → Ω) (hx0 : ∀ i, x i ≠ 0) (hμ : w (∏ i, x i) < 1) (A : Set Ω) (hAL : A ⊆ L)
    (hD : ∀ f ∈ R, f ∈ monomialFractionClosure w A R x) :
    ∀ f ∈ adicCompletion w R, f ∈ (closureSubfield w L : Set Ω) := by
  intro f hf
  apply Subfield.subset_closure
  intro ε hε
  obtain ⟨rs, -, hconv⟩ := hf
  obtain ⟨N₀, hN₀⟩ := hconv ε hε
  have h1 := hN₀ N₀ le_rfl
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hμ hε
  obtain ⟨-, hDj⟩ := hD _ (rs N₀).2
  obtain ⟨a, ha, m, hm, -, -, hq⟩ := hDj j
  have hμ0 : (∏ i, x i) ^ j ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => hx0 i)
  have hle := valuation_le_one_of_mem_adicCompletion w R hw hq
  rw [map_div₀] at hle
  have hpos : 0 < w ((∏ i, x i) ^ j) :=
    pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr hμ0)
  have h2 : w ((rs N₀ : Ω) - a / m) < ε := by
    have h3 := (div_le_one₀ hpos).mp hle
    rw [map_pow] at h3
    exact h3.trans_lt hj
  refine ⟨a / m, hL a (hAL ha) m (hAL hm), ?_⟩
  have h4 : f - a / m = (f - rs N₀) + ((rs N₀ : Ω) - a / m) := by ring
  rw [h4]
  exact w.map_add_lt h1 h2

theorem adicCompletion_subset_closureSubfield {p : ℕ} [Fact p.Prime] [CharP Ω p] {κ : Subfield Ω} (K : IntermediateField κ Ω)
    (A₀ : Subalgebra κ K) {N : ℕ} {τ : Fin N → Ω} (d : RegularLocalChartData p w κ τ)
    (hD : ∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring
      (fun i => ((d.x i : d.R) : Ω))) :
    adicCompletion w d.R.toSubring ⊆ (closureSubfield w (K : Set Ω) : Set Ω) := by
  intro f hf
  refine mem_closureSubfield_of_mem_adicCompletion w d.R.toSubring (regularLocalChartData_valuation_le_one d) (K : Set Ω) (fun a ha b hb => K.div_mem ha hb) _
    d.val.1 (regularLocalChartData_valuation_prod_lt_one d) _ ?_ (fun f hf => hD f hf) f hf
  rintro _ ⟨g, -, rfl⟩
  exact g.2

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CompletionInClosure
