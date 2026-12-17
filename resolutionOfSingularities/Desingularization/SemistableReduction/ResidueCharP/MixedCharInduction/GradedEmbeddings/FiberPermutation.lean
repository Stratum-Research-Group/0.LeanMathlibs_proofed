import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.FiberPermutation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GroupMovingSeriesExistence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SeriesOverPerfectSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LocalizationEvaluation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EvalOnClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.TransportedPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.RangeClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantParameters
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LetterStep
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.WordSetup
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ClassMap
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ClassWord
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MapCoeffsPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ClassWordSpecialization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EvalShape
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GenericBlock
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GroupMovingSeries
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.FixingFlatRank
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldFiniteRank
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.IsometryCharacter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.StabilizerFlatRank
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField IsAttachedSystem CoeffsInBaseField GradedEmbedding PointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding WordBaseData
universe uk

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
section
variable {k₀ k : Type uk} [Field k₀] {K κ I : Type*} [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k₀ κ] [Algebra k (OfResidueField κ)] [hT : CompatibleResidueGround k₀ k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) v N}
  {S : MoveSystem k₀ κ (isometries k (OfResidueField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsMoveSystemOfFamilies T S) (St : WordSetup S R sh)
  (hsh : ∀ y α, IsGenericBlock k₀ (S.L (S.xi y)) α →
    (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
    ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))
  [IsAlgClosed κ] (hinf : ¬ (algebraicMatroid k₀ κ).IsRkFinite univ) {n0 : ℕ} (hn : Algebra.trdeg k K ≤ n0)

namespace WordSetup
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField IsAttachedSystem CoeffsInBaseField GradedEmbedding PointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding WordBaseData
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure.WordBaseData hiding classMap classMap_neg_classMap groupElement groupElement_apply groupElement_inv_apply classMapFiberPerm fiberPerm_apply fiberPerm_mem_finiteRankSupportSubgroup reducedDenominator
include hsh hinf hn in
theorem classMap_neg_classMap {y₀ : PointClass k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0) (s : κ)
    (z : PointClass k κ v) (hz : S.xi z = S.xi y₀) : St.classMap hc α (-s) (St.classMap hc α s z) = z := by
  have hα' : aeval α (St.reducedDenominator hc z) ≠ 0 := by rw [St.aeval_reducedDenominator_of_grade_eq hc hz]; exact hα
  rw [← St.classMap_add hc hsh hinf hn z α hα', neg_add_cancel, St.classMap_zero hc hsh hinf hn z α hα']

noncomputable def fiberPerm {y₀ : PointClass k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) : Equiv.Perm (S.Fiber y₀) where
  toFun y := ⟨St.classMap hc α s y.1, (St.grade_classMap hc α s y.1).trans y.2⟩
  invFun y := ⟨St.classMap hc α (-s) y.1, (St.grade_classMap hc α (-s) y.1).trans y.2⟩
  left_inv y := Subtype.ext (St.classMap_neg_classMap hc hsh hinf hn hα s y.1 y.2)
  right_inv y := Subtype.ext (by
    have := St.classMap_neg_classMap hc hsh hinf hn hα (-s) y.1 y.2
    rwa [neg_neg] at this)

theorem fiberPerm_apply {y₀ : PointClass k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (y : S.Fiber y₀) : (St.fiberPerm hc hsh hinf hn hα s y).1 = St.classMap hc α s y.1 := rfl

theorem fiberPerm_mem_finiteRankSupportSubgroup {y₀ : PointClass k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) : St.fiberPerm hc hsh hinf hn hα s ∈ S.finiteRankSupportSubgroup y₀ := by
  refine ⟨fun g hg y y' e => ?_, range α ∪ {s}, ?_, fun g hg y => ?_⟩
  · have hu : aeval α (St.reducedDenominator hc y.1) ≠ 0 := by rw [St.aeval_reducedDenominator_of_grade_eq hc y.2]; exact hα
    have := St.classMap_smul hc g y.1 α s hu
    rw [S.Gp_res g hg] at this
    rw [fiberPerm_apply, fiberPerm_apply, e]
    exact this
  · exact (isRkFinite_range _ α).union (Matroid.isRkFinite_of_finite _ (finite_singleton s))
  · apply Subtype.ext
    have hu : aeval α (St.reducedDenominator hc y.1) ≠ 0 := by rw [St.aeval_reducedDenominator_of_grade_eq hc y.2]; exact hα
    have h1 : (fun i => S.res g.val (α i)) = α := funext fun i => hg _ (Or.inl ⟨i, rfl⟩)
    have h2 : S.res g.val s = s := hg _ (Or.inr rfl)
    have := St.classMap_smul hc g.val y.1 α s hu
    rw [h1, h2] at this
    rw [fiberPerm_apply, MoveSystem.Stabilizer.coe_smul, this, MoveSystem.Stabilizer.coe_smul, fiberPerm_apply]

open Classical in
noncomputable def groupElement (y₀ : PointClass k κ v) (α : Fin (M * N) → κ) (s : κ) : S.finiteRankSupportSubgroup y₀ :=
  if hα : aeval α (St.reducedDenominator hc y₀) ≠ 0 then ⟨_, St.fiberPerm_mem_finiteRankSupportSubgroup hc hsh hinf hn hα s⟩ else 1

theorem groupElement_apply {y₀ : PointClass k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0) (s : κ)
    (y : S.Fiber y₀) : ((St.groupElement hc hsh hinf hn y₀ α s).1 y).1 = St.classMap hc α s y.1 := by
  rw [groupElement, dif_pos hα]; rfl

theorem groupElement_inv_apply {y₀ : PointClass k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (y : S.Fiber y₀) : (((St.groupElement hc hsh hinf hn y₀ α s)⁻¹).1 y).1 = St.classMap hc α (-s) y.1 := by
  rw [groupElement, dif_pos hα]; rfl

end WordSetup
end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
