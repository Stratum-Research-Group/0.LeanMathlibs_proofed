import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ImageTranscendentals
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedEmbeddingDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LargeAndComplete
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField AbsorbingWords.hahnField_isAlgClosed
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField AbsorbingWords.hahnField_isAlgClosed
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
namespace GaussVariableAdjoin
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField AbsorbingWords.hahnField_isAlgClosed
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals
section
variable {kk : Type u} [Field kk] {gr : Desingularization.SemistableReduction.LevelIdeals.RankOneBase kk} {κ : Type u} [Field κ] [TeichmullerSeries.Parameters κ] [Algebra kk κ] [Algebra gr.Eb (OfResidueField κ)]
variable {p : ℕ} {K₀ : IntermediateField gr.Eb (OfResidueField κ)} {j : ℕ} {T : Fin j → OfResidueField κ} {N n nA : ℕ}
  {a : Fin N → OfResidueField κ} {FF : Fin n → ParameterFamily (adjoinParams K₀ T) a}
  {ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (OfResidueField κ) 1} {X : ChartTower p (adjoinParams K₀ T) a FF ℓA}

theorem baseField_le_adjoinParams_gaussVariable (Y : PushedEmbedding X) : K₀ ≤ adjoinParams (adjoinParams K₀ T) ![Y.u] := le_sup_left.trans le_sup_left

theorem param_mem_adjoinParams_gaussVariable (Y : PushedEmbedding X) (i : Fin j) : T i ∈ adjoinParams (adjoinParams K₀ T) ![Y.u] :=
  (le_sup_left : adjoinParams K₀ T ≤ adjoinParams (adjoinParams K₀ T) ![Y.u]) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self K₀ T i)

theorem gaussVariable_mem_adjoinParams (Y : PushedEmbedding X) : Y.u ∈ adjoinParams (adjoinParams K₀ T) ![Y.u] := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self _ ![Y.u] 0

noncomputable abbrev imageBaseField (Y : PushedEmbedding X) : IntermediateField gr.Eb (OfResidueField κ) :=
  (Y.Q.comp (IntermediateField.inclusion (baseField_le_adjoinParams_gaussVariable Y))).fieldRange

noncomputable def imageVars (Y : PushedEmbedding X) : Fin j → OfResidueField κ := fun i => Y.Q ⟨T i, param_mem_adjoinParams_gaussVariable Y i⟩

noncomputable def imageVarsSnoc (Y : PushedEmbedding X) : Fin (j + 1) → OfResidueField κ := Fin.snoc (α := fun _ => OfResidueField κ) (imageVars Y) Y.u

@[simp] theorem imageVarsSnoc_last (Y : PushedEmbedding X) : imageVarsSnoc Y (Fin.last j) = Y.u := by simp [imageVarsSnoc]
@[simp] theorem imageVarsSnoc_castSucc (Y : PushedEmbedding X) (i : Fin j) : imageVarsSnoc Y i.castSucc = imageVars Y i := by simp [imageVarsSnoc]

theorem adjoin_imageVarsSnoc_eq_fieldRange (Y : PushedEmbedding X) : adjoinParams (imageBaseField Y) (imageVarsSnoc Y) = Y.Q.fieldRange := by
  apply le_antisymm
  · refine sup_le ?_ ((adjoin_le_iff).2 ?_)
    · intro z hz
      obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
      exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
    · rintro _ ⟨i, rfl⟩
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [imageVarsSnoc_last]; exact AlgHom.mem_fieldRange.2 ⟨⟨Y.u, gaussVariable_mem_adjoinParams Y⟩, Y.Q_u _ rfl⟩
      · rw [imageVarsSnoc_castSucc]; exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
  · intro z hz
    obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    have hadj : ∀ i, imageVarsSnoc Y i ∈ adjoinParams (imageBaseField Y) (imageVarsSnoc Y) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self _ _
    have hLe : adjoinParams K₀ T ≤ adjoinParams (adjoinParams K₀ T) ![Y.u] := le_sup_left
    refine _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.AdjoinEmptyPoint.algHom_mem_of_mem_sup_adjoin Y.Q _ (adjoinParams K₀ T) (Set.range ![Y.u]) le_rfl (fun g hg => ?_)
      (fun g hg => ?_) f f.2
    · refine _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.AdjoinEmptyPoint.algHom_mem_of_mem_sup_adjoin Y.Q _ K₀ (Set.range T) (le_trans le_rfl hLe) (fun g' hg' => ?_)
        (fun g' hg' => ?_) g hg
      · refine (le_sup_left : imageBaseField Y ≤ _) (AlgHom.mem_fieldRange.2 ⟨⟨g', hg'⟩, ?_⟩)
        show Y.Q _ = Y.Q _; congr 1
      · obtain ⟨i, hi⟩ := hg'
        have : Y.Q g' = imageVars Y i := by
          show Y.Q _ = Y.Q _
          congr 1; exact Subtype.ext hi.symm
        rw [this, ← imageVarsSnoc_castSucc]; exact hadj _
    · obtain ⟨i, hi⟩ := hg
      have hi0 : i = 0 := Subsingleton.elim _ _
      subst hi0
      rw [Y.Q_u g hi.symm, ← imageVarsSnoc_last Y]; exact hadj _

theorem hasMonomialLocalUniformization_of_isTorusAction [IsAlgClosed kk] [Desingularization.SemistableReduction.LevelIdeals.MixedCharGround gr] [IsAlgClosed κ] [Fact p.Prime] [CharP kk p] (hLargeAndComplete : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsLargeAndComplete.{u})
    (hDv : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (OfResidueField κ) (normValuation _)) (Y : PushedEmbedding X) (H : PushHypotheses K₀ T a FF ℓA X Y)
    (htor : ∀ i, ∃ Φ₁ : ParameterFamily Y.Q.fieldRange (Fin.append a Y.c), Φ₁.IsTorusAction (imageBaseField Y) (imageVars Y) i ∧ Φ₁.g Y.u = Y.u)
    (hτ : ∃ τ, IsTorusOfParameter Y τ) : HasMonomialLocalUniformization (normValuation _) Y.Q.fieldRange := by
  obtain ⟨hBig, hC⟩ := hLargeAndComplete kk gr κ p H.inf H.hahn
  haveI : IsAlgClosed gr.Eb := gr.ground.1
  have := hC
  have : IsAlgClosed (OfResidueField κ) := LetterWord.ofResidueFieldIsAlgClosed κ
  have hw : ValuationCharts.GroundFields.IsGround gr.Eb (OfResidueField κ) (normValuation _) := hBig.ground
  have hg1 : IsGaussTuple (normValuation _) Y.Q.fieldRange.val (Fin.append a Y.c) 1 := isGaussTuple_fieldRange_embedding henselianIsRestrictedPowerSeries Y H.ga
  have heq := adjoin_imageVarsSnoc_eq_fieldRange Y
  rw [← heq]
  have hess : Algebra.EssFiniteType gr.Eb (imageBaseField Y) := by
    have := H.ess
    let Q' := Y.Q.comp (IntermediateField.inclusion (baseField_le_adjoinParams_gaussVariable Y))
    exact Algebra.EssFiniteType.of_surjective (Q'.codRestrict (imageBaseField Y).toSubalgebra fun x => ⟨x, rfl⟩)
      (fun ⟨z, hz⟩ => by obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hz; exact ⟨x, rfl⟩)
  have hu0 : Y.u ≠ 0 := by
    have h1 := Y.gauss.1 (Fin.castAdd _ 0)
    simp only [Fin.append_left, Matrix.cons_val_zero] at h1
    intro h0
    rw [h0, map_zero] at h1
    exact Y.ru_pos.ne h1
  have hne : ∀ i, imageVarsSnoc Y i ≠ 0 := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [imageVarsSnoc_last]; exact hu0
    · rw [imageVarsSnoc_castSucc]
      refine (map_ne_zero Y.Q).2 fun h0 => H.ai.ne_zero i ?_
      have := congrArg Subtype.val h0
      simpa using this
  refine _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.AdjoinEmptyPoint.hasMonomialLocalUniformization_adjoinParams_of_isTorusAction hw (hDv kk gr κ p H.inf H.hahn) (imageBaseField Y) (imageVarsSnoc Y) (Fin.append a Y.c) hess hne (heq ▸ hg1) ?_
    (H.elu (Y.Q.comp (IntermediateField.inclusion (baseField_le_adjoinParams_gaussVariable Y))))
  intro i
  refine Fin.lastCases ?_ (fun i₀ => ?_) i
  · obtain ⟨τ, ⟨hfix, l, hl⟩, -⟩ := hτ
    refine ⟨castField heq.symm τ, l, fun f hf => ?_, fun i' => ?_⟩
    · obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hf
      exact hfix _ ((le_sup_left : K₀ ≤ adjoinParams K₀ T) x.2)
    · refine Fin.lastCases ?_ (fun i'' => ?_) i'
      · rw [if_pos rfl, imageVarsSnoc_last]; exact hl
      · rw [if_neg (Fin.castSucc_ne_last i''), imageVarsSnoc_castSucc]
        exact hfix _ (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self K₀ T i'')
  · obtain ⟨Φ, ⟨l, hK, hT⟩, hu⟩ := htor i₀
    refine ⟨castField heq.symm Φ, l, hK, fun i' => ?_⟩
    refine Fin.lastCases ?_ (fun i'' => ?_) i'
    · rw [if_neg (Fin.castSucc_ne_last i₀).symm, imageVarsSnoc_last]; exact hu
    · simp only [imageVarsSnoc_castSucc, Fin.castSucc_inj]
      exact hT i''

end
end GaussVariableAdjoin
end PushedFamily
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
