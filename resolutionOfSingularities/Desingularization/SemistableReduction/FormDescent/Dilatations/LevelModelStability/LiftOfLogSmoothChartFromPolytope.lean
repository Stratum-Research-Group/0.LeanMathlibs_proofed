import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ToroidalChart
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartMonomialTerms
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LogSmoothChart
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitsAndRadicals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints
open Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
universe u

theorem existsLiftOfLogSmoothChart_of_polytopeMonoid_of_etaleLift {kk : Type u} [Field kk] (g : RankOneBase kk) (hM : ExistsLiftOfPolytopeMonoid g) (hE : EtaleLiftOfLogSmoothChart g) : ExistsLiftOfLogSmoothChart g := by
  intro L₀ ResField _ _ A'' ⟨r, s, m, t, eb, zb, hch⟩ hnfT hnftT
  obtain ⟨hle, -⟩ := hch.2.2.1
  by_cases hm : m = 0
  · refine ⟨0, fun Ks _ _ ξ B A' C ρ c y _ hB hBξ _ hρ _ hπB hT _ _ _ _ _ _ _ _ _ => ?_⟩
    exfalso
    subst hm
    have hTle : A'' ≤ residueImage ρ B := by
      first
        | exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.P.le_of_mem_spec hT
        | exact Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.P.le_of_mem_spec hT
        | exact Desingularization.SemistableReduction.TerminalPresentations.P.le_of_mem_spec hT
        | exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.le_of_mem_spec hT
        | exact Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.le_of_mem_spec hT
        | exact Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.le_of_mem_spec hT
        | exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.le_of_mem_spec hT
        | exact hT.1
        | exact hT.le
        | exact hT.2.1
        | exact hT.1.1
        | exact hT.2
        | exact hT
        | (simp only [spec, Set.mem_setOf_eq] at hT; exact hT.1)
        | exact?
    have hq : ((L₀.subfieldUniformizer)⁻¹, (0 : Fin r → ℤ)) ∈ polytopeMonoid L₀ t := fun s => s.elim0
    have h1 : monomialTerm eb ((L₀.subfieldUniformizer)⁻¹, (0 : Fin r → ℤ)) ∈ residueImage ρ B :=
      hTle (hle (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hq, rfl⟩))))
    rw [monomialTerm_const] at h1
    obtain ⟨w, hwB, hw⟩ := mem_residueImage_iff.1 h1
    have hpi0 : L₀.subfieldUniformizer ≠ 0 := fun h => L₀.ne (congrArg Subtype.val h)
    let pI : L₀.valuation.integer := ⟨L₀.subfieldUniformizer, le_of_lt L₀.lt⟩
    have hρp : ρ (algebraMap L₀.valuation.integer ξ pI) = algebraMap L₀.E ResField L₀.subfieldUniformizer := ρ.commutes pI
    have hN : ((1 - algebraMap L₀.valuation.integer ξ pI * w : ξ) : Ks) ∈ nonunitsIn ξ :=
      ⟨(1 - algebraMap L₀.valuation.integer ξ pI * w : ξ).2, (hρ.2 _).1 (by
        rw [map_sub, map_one, map_mul, hρp, hw, map_inv₀, mul_inv_cancel₀ (by simpa using hpi0), sub_self])⟩
    have hc : ((1 - algebraMap L₀.valuation.integer ξ pI * w : ξ) : Ks) = 1 - uniformizerInField L₀ Ks * w := by push_cast; rfl
    rw [hc] at hN
    rcases hB (uniformizerInField L₀ Ks * w) (B.mul_mem hπB.1 hwB) with h | h
    · refine hπB.2 ⟨hπB.1, left_ne_zero_of_mul h.2.1, ?_⟩
      have e1 : (uniformizerInField L₀ Ks)⁻¹ = w * (uniformizerInField L₀ Ks * w)⁻¹ := by
        rw [mul_inv, mul_comm (uniformizerInField L₀ Ks)⁻¹, mul_inv_cancel_left₀ (right_ne_zero_of_mul h.2.1)]
      rw [e1]; exact B.mul_mem hwB h.2.2
    · exact hN.2 (isUnitIn_of_le hBξ h)
  · have hm' : 0 < m := Nat.pos_of_ne_zero hm
    obtain ⟨N, hN⟩ := hM L₀ r m t hm'
    refine ⟨N, fun Ks _ _ ξ B A' C ρ c y hξ hB hBξ hA'B hρ hπξ _ hT hTA' hcl htr hz hC hCf hBC hnfS hnftS => ?_⟩
    have hTle : A'' ≤ residueImage ρ B := by
      first
        | exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.P.le_of_mem_spec hT
        | exact Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.P.le_of_mem_spec hT
        | exact Desingularization.SemistableReduction.TerminalPresentations.P.le_of_mem_spec hT
        | exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.le_of_mem_spec hT
        | exact Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.le_of_mem_spec hT
        | exact Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.le_of_mem_spec hT
        | exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.le_of_mem_spec hT
        | exact hT.1
        | exact hT.le
        | exact hT.2.1
        | exact hT.1.1
        | exact hT.2
        | exact hT
        | (simp only [spec, Set.mem_setOf_eq] at hT; exact hT.1)
        | exact?
    have hPT := hle.trans hTle
    obtain ⟨e, he, heB⟩ := hN Ks ResField eb ξ B A' ρ hξ hB hBξ hA'B hρ hπξ
      (fun q hq => hPT (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩)))) hTA' hz
    have hzl : ∀ i, ∃ w : Ks, w ∈ B ∧ ∃ h : w ∈ ξ, ρ ⟨w, h⟩ = zb i := fun i => by
      obtain ⟨w, hw, hw'⟩ := mem_residueImage_iff.1 (hPT (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))))
      exact ⟨w, hw, w.2, hw'⟩
    choose z hzB hzξ using hzl
    obtain ⟨A₁, h1, h2, h3⟩ := hE L₀ Ks ResField A'' r s m t eb zb hch hm' ξ B C ρ c y e z hξ hB hBξ hρ hT hcl htr he heB
      (fun i => ⟨hzB i, hzξ i⟩) hC hCf hBC hnfS hnftS hnfT hnftT
    exact ⟨A₁, ⟨r, s + c, m, t, e, Fin.append z y, h1⟩, h2, h3⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
