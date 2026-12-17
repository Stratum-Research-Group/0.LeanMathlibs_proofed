import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.AlgebraicClosureMembership
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SpecializationMemHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartAdjoinVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall
namespace SecondChartPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem specialization_mem_algebraicClosure [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hL : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselianFunctionValuesMemHenselization k Ω) (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω)
    (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (j : Fin Z.m) (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (ϑ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.IsSpecialization Z j c ϑ)
    (x : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) : ϑ x ∈ algebraicClosure (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) Ω := by
  obtain ⟨B₂, hB₂, hR₂⟩ := X.C₂.aff
  obtain ⟨C₂', A₂', hC2⟩ :=
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.exists_productChart (X := X) Z hB inferInstance inferInstance inferInstance B₂ hB₂ hR₂
  have hLh := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.specializationMemHenselization_of_henselianFunctionValues hL Z j hj hB inferInstance inferInstance inferInstance
    B₂ C₂' A₂' hB₂ hR₂ hC2 c ϑ hTh
  have hA := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.isAffineModel_adjoinVars hB Z).1
  obtain ⟨g, hg, h, hh, hx⟩ := (hA.2.2 x).1 x.2
  have hgF : g ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := (hA.2.2 g).2 ⟨g, hg, 1, one_mem _, by simp⟩
  have hhF : h ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := (hA.2.2 h).2 ⟨h, hh, 1, one_mem _, by simp⟩
  have e : x = ⟨g, hgF⟩ / ⟨h, hhF⟩ := Subtype.ext (by rw [hx]; rfl)
  rw [e, map_div₀]
  exact div_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.mem_algebraicClosure_of_mem_localHenselization C₂' (hLh _ hg)) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.mem_algebraicClosure_of_mem_localHenselization C₂' (hLh _ hh))

theorem mem_firstChart_ring_of_mem_henselization [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hL : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselianFunctionValuesMemHenselization k Ω) (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω)
    (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (j : Fin Z.m) (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (ϑ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.IsSpecialization Z j c ϑ)
    (C' : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) ϑ.fieldRange) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C'.R)
    (hGa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val (Fin.append a Y.c) 1)
    (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a) (hfS : (f : Ω) ∈ S) : (f : Ω) ∈ X.C₁.R := by
  have hfS' : (f : Ω) ∈ (S : Set Ω) := hfS
  rw [hS] at hfS'
  have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.mem_algebraicClosure_of_mem_localHenselization C' hfS'
  have h2 : (f : Ω) ∈ algebraicClosure (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) Ω := by
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.mem_algebraicClosure_trans (fun y hy => ?_) h1
    obtain ⟨x, rfl⟩ := hy
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.specialization_mem_algebraicClosure hL hB Z j hj c ϑ hTh x
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.mem_ring_of_mem_algebraicClosure X.C₁ (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.base_le_adjoinParams_gaussVar Z) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isGaussTuple_of_append hGa) f h2

end SecondChartPoints
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords
