import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TranscendenceDegreeRank
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem codimDimension_of_modelProperties (hExistsUniqueGaussPoint : GlobalPrincipalization.ExistsUniqueGaussPoint vk) (hTrdegResidueFieldBound : GlobalPrincipalization.TrdegResidueFieldBound vk) (hM : CommutativeAlgebra.ModelProperties vk) :
    Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.HasCodimDimAddRank vk := by
  intro A w hw
  obtain ⟨hwR, hw1, R, hRX, hwc⟩ := hw
  obtain ⟨l, hl⟩ := TrdegRankDecomposition.exists_isPresentationWordAt A.c hRX
  have hmod : A.F.IsAdmissibleBlowup A.F.X := (hM.self A.F).1
  have hopen : IsOpenSubspace A.F.X A.F.X := ⟨subset_rfl, fun R hR => by
    obtain ⟨B, hB, _, hRB, hs⟩ := A.F.inv R hR
    exact ⟨B, hB, hRB, hs⟩⟩
  obtain ⟨⟨η, hη, _⟩, hη2⟩ :=
    hExistsUniqueGaussPoint A.K A.j A.F A.F.X A.F.X A.c hmod hopen A.F.inv w ⟨hwR, hw1, R, hRX, hwc⟩
  obtain ⟨_, _, ξ, hξX, hξc⟩ := (hη2 η hη).1
  have htr : Algebra.trdeg k A.K ≤ ((0 + (A.degreeZeroTrdeg + A.rank) : ℕ) : Cardinal) := by
    rw [TrdegRankDecomposition.trdeg_eq_degreeZeroTrdeg_add_rank hTrdegResidueFieldBound A.F (TrdegRankDecomposition.exists_trdeg_eq_nat_of_one_mem_boundaryIdeal A.F hwR hw1), zero_add]
    rfl
  exact ⟨R, hRX, hwc, l, hl, η, hη, ξ, hξX, hξc, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
    htr, fun i => Fin.elim0 i, TrdegRankDecomposition.leadingCoeffsAlgIndependent_fin_zero _ _ _⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
