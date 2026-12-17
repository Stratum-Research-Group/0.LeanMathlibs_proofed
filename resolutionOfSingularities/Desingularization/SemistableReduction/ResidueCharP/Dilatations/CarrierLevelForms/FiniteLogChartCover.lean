import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartCover
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.RankOneBaseAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LocallyGeneratedIdeals
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_finite_away_logChart_cover (hGC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint g.vE) (π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) (A : Subalgebra g.vE.integer K) (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A)
    (hgen : ∃ T : Set K, T.Finite ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsGeneratedOn A π T) (hG : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates π R) :
    ∃ T : Finset K, (∀ f ∈ T, f ∈ A ∧ f ≠ 0 ∧ ∃ (r c d : ℕ) (e : Fin r → Kˣ) (Q : Set (g.Eb × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K)
      (a₀ : g.Eb × (Fin r → ℤ)), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) e Q y W a₀) ∧ ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, ∃ f ∈ T, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R f := by
  classical
  have hB := NormalizedBlowupCharts.specLocalization_rankOneBase g
  set F : Set K := {f | f ∈ A ∧ f ≠ 0 ∧ ∃ (r c d : ℕ) (e : Fin r → Kˣ) (Q : Set (g.Eb × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K)
      (a₀ : g.Eb × (Fin r → ℤ)), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) e Q y W a₀} with hF
  have hloc : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, ∃ f ∈ F, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R f := by
    intro R hR
    obtain ⟨C⟩ := hG R hR
    obtain ⟨f, hf, hfU, a₀, hL⟩ := hGC K π A R hA hR hgen C
    exact ⟨f, ⟨hf, hfU.2.1, _, _, _, _, _, _, _, _, hL⟩, hfU⟩
  have h1 : (1 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A F := by
    refine hB.span_local.2 fun R hR => ?_
    obtain ⟨f, hf, hfU⟩ := hloc R hR
    have : (1 : K) = (⟨f⁻¹, hfU.2.2⟩ : R) • f := by
      show (1 : K) = f⁻¹ * f
      rw [inv_mul_cancel₀ hfU.2.1]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hf)
  obtain ⟨T, hFinsetSubset, hT1⟩ := Submodule.mem_span_finite_of_mem_span h1
  refine ⟨T, fun f hf => hFinsetSubset hf, fun R hR => ?_⟩
  by_contra hno
  push_neg at hno
  have hAR := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.le_of_mem_spec hB hR
  have hlR := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.isLocalSubalgebra_of_mem_spec hB hR
  have hsub : (T : Set K) ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := fun f hf => ⟨hAR (hFinsetSubset hf).1, hno f hf⟩
  have h2 : (1 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (T : Set K) := hB.span_local.1 hT1 R hR
  have h3 : (1 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) :=
    (Submodule.span_mono hsub) h2
  rw [hB.nonU_add hlR] at h3
  exact h3.2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
end

theorem logChartCoverOfGoodCharts_of_logChartNearGoodPoint {kk : Type u} [Field kk] (g : RankOneBase kk) (hGC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint g.vE) : LogChartCoverOfGoodCharts g := by
  classical
  rintro K _ _ π V ⟨s, hs, hch, rfl⟩ hG
  have h1 : ∀ A ∈ s, ∃ T : Finset K, (∀ f ∈ T, f ∈ A ∧ f ≠ 0 ∧ ∃ (r c d : ℕ) (e : Fin r → Kˣ) (Q : Set (g.Eb × (Fin r → ℤ))) (y : Fin c → K)
      (W : Fin d → K) (a₀ : g.Eb × (Fin r → ℤ)), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) e Q y W a₀) ∧
      ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, ∃ f ∈ T, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R f := fun A hA =>
    exists_finite_away_logChart_cover hGC π A (hch A hA).1 (hch A hA).2 fun R hR => hG R (Set.mem_iUnion₂.2 ⟨A, hA, hR⟩)
  choose! T hT1 hT2 using h1
  refine ⟨⋃ A ∈ s, (fun f => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) '' (T A : Set K), hs.biUnion fun A _ => (T A).finite_toSet.image _, ?_, ?_⟩
  · intro A' hA'
    simp only [Set.mem_iUnion, Set.mem_image] at hA'
    obtain ⟨A, hA, f, hf, rfl⟩ := hA'
    exact (hT1 A hA f hf).2.2
  · ext R
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨A, hA, hR⟩
      obtain ⟨f, hf, hfU⟩ := hT2 A hA R hR
      exact ⟨_, ⟨A, hA, f, hf, rfl⟩, (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.mem_spec_away_iff (NormalizedBlowupCharts.specLocalization_rankOneBase g) (hch A hA).1 (hT1 A hA f hf).1 (hT1 A hA f hf).2.1).2 ⟨hR, hfU⟩⟩
    · rintro ⟨_, ⟨A, hA, f, hf, rfl⟩, hR⟩
      exact ⟨A, hA, ((Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.mem_spec_away_iff (NormalizedBlowupCharts.specLocalization_rankOneBase g) (hch A hA).1 (hT1 A hA f hf).1 (hT1 A hA f hf).2.1).1 hR).1⟩

end Desingularization.SemistableReduction.LevelIdeals
