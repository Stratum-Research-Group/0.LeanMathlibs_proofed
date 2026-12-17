import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.MonomialDenominatorsOfSubalgebras
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def numParameters (Ps : List (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation vk K)) : ℕ := 1 + (Ps.map LocalPresentation.N).sum

theorem numVars_le_numParameters (Ps : List (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation vk K)) : ∀ p ∈ Ps, p.N ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.numParameters Ps := by
  intro p hp
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.numParameters
  induction Ps with
  | nil => exact absurd hp (List.not_mem_nil)
  | cons q l ih =>
    rcases List.mem_cons.1 hp with rfl | h
    · simp only [List.map_cons, List.sum_cons]; omega
    · have := ih h; simp only [List.map_cons, List.sum_cons]; omega

def parameterEmbedding (Ps : List (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation vk K)) {N : ℕ} (hN : ∀ p ∈ Ps, p.N ≤ N) (t : Fin Ps.length) :
    Fin (Ps.get t).N ↪ Fin N :=
  Fin.castLEEmb (hN _ (List.get_mem Ps t))

theorem trdeg_imageField_lt_countable {Ω : Type u} [Field Ω] [Algebra k Ω] (P : K →ₐ[k] Ω) (L : IntermediateField k Ω)
    (hL : ∀ z, z ∈ L ↔ ∃ f, P f = z) (hK : Algebra.EssFiniteType k K) :
    Algebra.trdeg k L < Cardinal.aleph0 := by
  have hLe : L = P.fieldRange := by
    ext z; rw [hL z, AlgHom.mem_fieldRange]
  subst hLe
  rw [AlgHom.fieldRange_eq_map, ← (IntermediateField.equivMap ⊤ P).trdeg_eq,
    IntermediateField.topEquiv.trdeg_eq]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.GaussTupleIndependence.trdeg_finite_of_essFiniteType hK

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding
