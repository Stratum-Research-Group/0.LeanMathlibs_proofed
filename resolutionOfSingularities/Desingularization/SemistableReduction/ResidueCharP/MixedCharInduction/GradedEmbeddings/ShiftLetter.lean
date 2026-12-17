import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ShiftLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ChartPolynomialRing
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ThetaCoordinate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionLaws
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianActionSubring
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction hiding ParamPolyRing exists_henselianFunction_residue_one_of_ne_zero StandingHypotheses maxIdealExtension startingAction exists_henselianFunction_startingAction_eq_mul mem_closure_henselianActionSubring shiftLetter adjoinValuation
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

variable {k κ : Type u} [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)]
  {K : IntermediateField k (OfResidueField κ)} {Ch : ValuationChart (normValuation (OfResidueField κ)) K} {j : Fin Ch.c} {r : ℝ≥0}
  {u : OfResidueField κ} {e : OfResidueField κ} {θ : OfResidueField κ} {G : Polynomial (OfResidueField κ)}
  [CompleteSpace (OfResidueField κ)] [IsAlgClosed (OfResidueField κ)]

theorem exists_henselianFunction_factor_shiftAction (hO : HenselianFunctionOverconvergent.{u}) (hgp : ∃ s₀ : Fin 1 → OfResidueField κ,
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussPoint (restrictPoint (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val (adjoinValuation K u).integer) s₀)
    (H : StandingHypotheses Ch j r u) (he : e = 1 ∨ e = -1)
    (hstd : Ch.IsStandardEtalePresentation θ G)
    (hS : ExistsUniqueHenselSolution (ValuationRingPoly K u) (OfResidueField κ) (maximalExtendedIdeal K u))
    (f : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ))) (hf : f ≠ 0) :
    ∃ c : (adjoinValuation K u).integer, adjoinValuation K u c.1 = 1 ∧
      ∃ g : (ValuationRingPoly K u →+* OfResidueField κ) → OfResidueField κ, IsHenselianFunctionWithResidue (maximalExtendedIdeal K u) g (C c) ∧
        ∀ (P : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →ₐ[k] OfResidueField κ) (s : Fin 1 → OfResidueField κ),
          IsIsometricPoint (adjoinValuation K u) P → (∀ i, ‖s i‖ ≤ 1) →
          shiftAction (C := Ch) (j := j) (r := r) P (e * s 0) f = P f * g (evalPoint (restrictPoint P (adjoinValuation K u).integer) s) := by
  obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 (mem_closure_henselianActionSubring H he hstd hS f.2)
  rw [Subring.closure_eq] at hy hz
  have hz0 : z ≠ 0 := by
    rintro rfl; apply hf; apply Subtype.ext; rw [← hyz, div_zero]; rfl
  have hy0 : y ≠ 0 := by
    rintro rfl; apply hf; apply Subtype.ext; rw [← hyz, zero_div]; rfl
  obtain ⟨hy1, gy, hgy, hgy'⟩ := exists_unit_factor_of_actsHenselianly hO hgp H he hy hy0
  obtain ⟨hz1, gz, hgz, hgz'⟩ := exists_unit_factor_of_actsHenselianly hO hgp H he hz hz0
  have hfyz : f = ⟨y, hy1⟩ / ⟨z, hz1⟩ :=
    Subtype.ext (by rw [IntermediateField.coe_div]; exact hyz.symm)
  refine ⟨1, by simp, fun π => gy π * (gz π)⁻¹, ?_, fun P s hP hs => ?_⟩
  · have := IsHenselianFunction.isHenselianFunctionWithResidue_mul hgy (IsHenselianFunction.isHenselianFunctionWithResidue_inv (u := 1) hgz (by simp))
    rw [map_one]; simpa using this
  · rw [hfyz, map_div₀, map_div₀, hgy' P s hP (hs 0), hgz' P s hP (hs 0), div_eq_mul_inv, mul_inv,
      div_eq_mul_inv]
    ring

noncomputable def shiftLetter (hO : HenselianFunctionOverconvergent.{u}) (hgp : ∃ s₀ : Fin 1 → OfResidueField κ,
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussPoint (restrictPoint (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val (adjoinValuation K u).integer) s₀)
    (H : StandingHypotheses Ch j r u) (e : OfResidueField κ) (he : e = 1 ∨ e = -1)
    (hstd : Ch.IsStandardEtalePresentation θ G)
    (hS : ExistsUniqueHenselSolution (ValuationRingPoly K u) (OfResidueField κ) (maximalExtendedIdeal K u)) : EntireLetter k (adjoinValuation K u) (OfResidueField κ) 1 where
  act := fun P s => shiftAction (C := Ch) (j := j) (r := r) P (e * s 0)
  hf := fun f hf => by
    obtain ⟨c, hc, g, hg, hg'⟩ := exists_henselianFunction_factor_shiftAction hO hgp H he hstd hS f hf
    exact ⟨c, hc, g, hg, hg'⟩

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
