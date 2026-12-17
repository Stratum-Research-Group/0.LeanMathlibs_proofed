import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.RationalRankValues
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.NewtonIteration
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem norm_le_one_and_mem_of_mem_ring (C : ValuationChart (normValuation Ω) K) {f : Ω} (hf : f ∈ C.R) : ‖f‖ ≤ 1 ∧ f ∈ K := by
  obtain ⟨B, hB, hR⟩ := C.aff
  have hf' : f ∈ localizationAtCenter (normValuation Ω) B := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf'
  have hgK : g ∈ K := (hB.2.2 g).2 ⟨g, hg, 1, one_mem _, by simp⟩
  have hhK : h ∈ K := (hB.2.2 h).2 ⟨h, hh, 1, one_mem _, by simp⟩
  refine ⟨?_, div_mem hgK hhK⟩
  have h1 : ‖h‖ = 1 := by
    have := congrArg (fun z : ℝ≥0 => (z : ℝ)) hh1
    simpa using this
  have h2 : ‖g‖ ≤ 1 := by
    have := NNReal.coe_le_coe.2 (hB.2.1 g hg)
    simpa using this
  rw [norm_div, h1, div_one]
  exact h2

theorem norm_le_one_of_mem_ring (C : ValuationChart (normValuation Ω) K) {f : Ω} (hf : f ∈ C.R) : ‖f‖ ≤ 1 :=
  (norm_le_one_and_mem_of_mem_ring C hf).1

theorem mem_of_mem_ring (C : ValuationChart (normValuation Ω) K) {f : Ω} (hf : f ∈ C.R) : f ∈ K :=
  (norm_le_one_and_mem_of_mem_ring C hf).2

theorem localizationAtCenter_subset_ring (C : ValuationChart (normValuation Ω) K) : localizationAtCenter (normValuation Ω) C.R ⊆ C.R := by
  obtain ⟨B, hB, hR⟩ := C.aff
  rintro f ⟨g, hg, h, hh, hh1, rfl⟩
  have hg' : g ∈ localizationAtCenter (normValuation Ω) B := by rw [← hR]; exact hg
  have hh' : h ∈ localizationAtCenter (normValuation Ω) B := by rw [← hR]; exact hh
  obtain ⟨g1, hg1, g2, hg2, hg21, rfl⟩ := hg'
  obtain ⟨h1, hh1', h2, hh2, hh21, rfl⟩ := hh'
  show _ ∈ (C.R : Set Ω)
  rw [hR]
  have hg20 : g2 ≠ 0 := by
    intro e; rw [e, map_zero] at hg21; exact zero_ne_one hg21
  have hh20 : h2 ≠ 0 := by
    intro e; rw [e, map_zero] at hh21; exact zero_ne_one hh21
  have hh1n : normValuation Ω h1 = 1 := by
    rw [map_div₀, hh21, div_one] at hh1; exact hh1
  have hh10 : h1 ≠ 0 := by
    intro e; rw [e, map_zero] at hh1n; exact zero_ne_one hh1n
  refine ⟨g1 * h2, mul_mem hg1 hh2, g2 * h1, mul_mem hg2 hh1',
    by rw [map_mul, hg21, hh1n, one_mul], ?_⟩
  field_simp

theorem mem_localHenselization_of_mem_ring (C : ValuationChart (normValuation Ω) K) {f : Ω} (hf : f ∈ C.R) : f ∈ localHenselization (normValuation Ω) C.R := by
  have h0 : (0 : Ω) ∈ localizationAtCenter (normValuation Ω) C.R := ⟨0, zero_mem _, 1, one_mem _, by simp, by simp⟩
  have h1 : (1 : Ω) ∈ localizationAtCenter (normValuation Ω) C.R := ⟨1, one_mem _, 1, one_mem _, by simp, by simp⟩
  refine ⟨Polynomial.X, 0, 0, Polynomial.monic_X, fun i => ?_, h0, by simp, by simp, by simp, ?_⟩
  · rw [Polynomial.coeff_X]
    split_ifs
    exacts [h1, h0]
  · exact ⟨f, Algebra.mem_sup_left hf, 1, one_mem _, by simp, by simp⟩

theorem localHenselization_subset_closure (C : ValuationChart (normValuation Ω) K) : localHenselization (normValuation Ω) C.R ⊆ closure (K : Set Ω) := by
  rintro g ⟨G, θ₀, θ, hGm, hGc, hθ₀, hGθ, hd, hθ, hg⟩
  have hR : IsHenselRoot (normValuation Ω) C.R G θ₀ θ :=
    ⟨hGm, fun i => localizationAtCenter_subset_ring C (hGc i), localizationAtCenter_subset_ring C hθ₀, hGθ, hd, hθ⟩
  have hA : ∀ f ∈ C.R, normValuation Ω f ≤ 1 := fun f hf => by
    have := norm_le_one_of_mem_ring C hf
    show ‖f‖₊ ≤ 1
    exact_mod_cast this
  have hF : C.R ≤ K.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) :=
    fun f hf => mem_of_mem_ring C hf
  have hsub := hR.adjoin_subset_henselization hA hF
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hg
  have hle : C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) {θ} ≤
      (K ⊔ k⟮θ⟯ : IntermediateField k Ω).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) :=
    sup_le (hF.trans (fun x hx => (le_sup_left : K ≤ K ⊔ k⟮θ⟯) hx))
      (Algebra.adjoin_le (Set.singleton_subset_iff.2
        ((le_sup_right : k⟮θ⟯ ≤ K ⊔ k⟮θ⟯) (IntermediateField.mem_adjoin_simple_self k θ))))
  have hmem : a / b ∈ (K ⊔ k⟮θ⟯ : IntermediateField k Ω) := div_mem (hle ha) (hle hb)
  have hh := hsub hmem
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨c, hc, hc'⟩ := hh.2 ⟨ε, hε.le⟩ (by exact_mod_cast hε)
  refine ⟨c, hc, ?_⟩
  rw [dist_eq_norm]
  have := NNReal.coe_lt_coe.2 hc'
  exact this

end PushedEmbedding
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
