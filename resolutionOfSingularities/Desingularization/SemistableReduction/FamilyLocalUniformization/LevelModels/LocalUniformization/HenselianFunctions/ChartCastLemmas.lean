import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedValuationInduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialDenominatorsAffineModel
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExpansionCoeffUniqueness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CenterSubalgebraSupAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerLevels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleRestriction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleSwap
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.CoordinateRingCast
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedValuationInduction

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_lt_coeff_mul_pow_of_radius_lt_radiusBound {L : IntermediateField k Ω} (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L) (hth : 0 < A.radius) (hcap : A.radius < A.cap)
    {γ : ℝ≥0} (hγ : 1 < γ) : ∃ (f : L) (e : ℕ) (t : ℝ≥0), t < A.radius * γ ∧ ‖(f : Ω)‖₊ < ‖A.coeff e f‖₊ * t ^ e := by
  have hth1 : A.radius < 1 := hcap.trans A.cap_lt
  have hlt : A.radius < min (A.radius * γ) 1 := lt_min (lt_mul_of_one_lt_right hth hγ) hth1
  obtain ⟨t, ht1, ht2⟩ := exists_between hlt
  have hnf : ¬ A.IsContractiveOnDisc t := by
    intro hF
    have hbdd : BddAbove {t : ℝ≥0 | t ≤ 1 ∧ A.IsContractiveOnDisc t} := ⟨1, fun s hs => hs.1⟩
    have hle : t ≤ sSup {t : ℝ≥0 | t ≤ 1 ∧ A.IsContractiveOnDisc t} :=
      le_csSup hbdd ⟨ht2.le.trans (min_le_right _ _), hF⟩
    have hth' : A.radius = sSup {t : ℝ≥0 | t ≤ 1 ∧ A.IsContractiveOnDisc t} := by
      unfold Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow.radius
      rcases le_total A.cap (sSup {t : ℝ≥0 | t ≤ 1 ∧ A.IsContractiveOnDisc t}) with h | h
      · exfalso
        have : A.radius = A.cap := by unfold Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow.radius; exact min_eq_left h
        exact absurd this (ne_of_lt hcap)
      · exact min_eq_right h
    rw [← hth'] at hle
    exact absurd ht1 (not_lt.2 hle)
  unfold Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow.IsContractiveOnDisc at hnf
  push Not at hnf
  obtain ⟨f, e, hfe⟩ := hnf
  exact ⟨f, e, t, lt_of_lt_of_le ht2 (min_le_left _ _), hfe⟩

theorem flowCoeffsIntegral_congr {L : IntermediateField k Ω} {A A' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L} (h : ∀ e f, A.coeff e f = A'.coeff e f)
    (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) (z : Ω) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowCoeffsIntegral A C z ↔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowCoeffsIntegral A' C z := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowCoeffsIntegral; simp only [h]

theorem hasUnitFlowCoeff_congr {L : IntermediateField k Ω} {A A' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L} (h : ∀ e f, A.coeff e f = A'.coeff e f)
    (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) (z : Ω) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HasUnitFlowCoeff A C z ↔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HasUnitFlowCoeff A' C z := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HasUnitFlowCoeff; simp only [h]

theorem range_append_singleton {m : ℕ} (u : Ω) (b : Fin m → Ω) :
    Set.range (Fin.append ![u] b) = insert u (Set.range b) := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.range_append]
  ext x; simp [Set.mem_insert_iff, eq_comm]

theorem isExtendedBy_castExpansionMap {L L₁ L₂ : IntermediateField k Ω} (A₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L) (h : L₁ = L₂) (h₁ : L ≤ L₁) (h₂ : L ≤ L₂)
    (Z : Set Ω) (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L₁) (hA : A₀.IsExtendedBy h₁ Z A) : A₀.IsExtendedBy h₂ Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.castExpansionMap h A) := by
  subst h; unfold Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.castExpansionMap; exact hA

theorem eqRec_eq_castChart {L L' : IntermediateField k Ω} (h : L = L') (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) : h ▸ C = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.castChart h C := by
  subst h; unfold Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.castChart; rfl

theorem isAffineModel_of_eq {L L' : IntermediateField k Ω} (h : L = L') {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (hA : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L A) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L' A := h ▸ hA

theorem range_append_cast {m s t : ℕ} (b : Fin m → Ω) (u : Fin s → Ω) (hm : t = m + s) (B : Fin t → Ω)
    (hB : ∀ i, B i = Fin.append b u (Fin.cast hm i)) : Set.range B = Set.range b ∪ Set.range u := by
  rw [← Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.range_append]
  ext x; constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, (hB i).symm⟩
  · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hm.symm i, by rw [hB]; rfl⟩

end PushedValuationInduction
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
