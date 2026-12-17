import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableChartTheorem.MonomialDecomposition.LevelData
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelLogCoordinates
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LogChartProperties
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

variable {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk)

theorem monomial_eq_unit_mul_prod_zpow_of_isPoint [IsAlgClosed kk] (p : ℕ) [Fact p.Prime] [CharP kk p] (K : Type u) [Field K] [Algebra g.Eb K]
    (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R' : Subalgebra g.vE.integer K) (Cg : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R' (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R'))
    (hF : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R') (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R')
    (he : ∀ i, (Cg.e i : K) ∈ Set.range L.incl) (hy : ∀ i, Cg.y i ∈ Set.range L.incl) (hW : ∀ i, Cg.W i ∈ Set.range L.incl)
    (ht : ∀ s i, ((Cg.t s i : g.Eb)) ∈ L.E) (hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (L.comapSubalgebra R')) :
    ∀ m ∈ Desingularization.LogRegularModels.monomials L.uniformizerIdeal (L.comapSubalgebra R'), ∃ u : L.formField, Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R') u ∧ ∃ (a : Fin Cg.r → ℤ) (n : ℤ),
      L.incl m = L.incl u * ((∏ i, Cg.e i ^ a i : Kˣ) : K) * algebraMap g.Eb K L.ϖ ^ n := by
  intro m hm
  obtain ⟨τ, hτ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuation_eq_uniformizer_zpow L.toDiscretelyValuedSubfield Cg.t ht
  choose ys hys using hy
  choose Ws hWs using hW
  obtain ⟨a, -, hu⟩ := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.monomialDivisorUnitTimesMonomial kk p L.formField L.uniformizerIdeal (L.comapSubalgebra R') hpt
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelLogCoord p L R' hF hV hP Cg he ys hys Ws hWs τ hτ) m hm
  refine ⟨_, hu, fun i => a (Fin.castSucc i), a (Fin.last Cg.r), ?_⟩
  have h0 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L Cg.e he) a ≠ 0 := Units.ne_zero _
  have h1 : L.incl (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L Cg.e he) a) =
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm Cg.e (L.ϖ ^ a (Fin.last Cg.r), fun i => a (Fin.castSucc i)) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_prod_levelCoordinates_zpow L Cg.e he a
  have h2 : m = m / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L Cg.e he) a * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L Cg.e he) a :=
    (div_mul_cancel₀ m h0).symm
  conv_lhs => rw [h2, map_mul, h1]
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm
  simp only [map_zpow₀]
  change _ = L.incl (m / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L Cg.e he) a) * _ * _
  ring

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels
