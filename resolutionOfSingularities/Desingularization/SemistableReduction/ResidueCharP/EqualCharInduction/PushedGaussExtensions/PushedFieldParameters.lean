import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ImageTranscendentals
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFamily
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.LargeCompleteAmbientField
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
namespace GaussVariableAdjoin
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals hiding baseFieldImage imageTranscendentalsSnoc imageTranscendentalsSnoc_castSucc imageTranscendentalsSnoc_last imageTranscendentals
section
variable {kk : Type u} [Field kk] {gr : Desingularization.SemistableReduction.LevelIdeals.RankOneBase kk} [Desingularization.SemistableReduction.EqualCharHahnFields.GroundWithCoefficientField gr] {κ : Type u} [Field κ] [Algebra kk κ] [Algebra gr.Eb (AbsorbingWords.RealHahnSeriesField κ)]
variable {p : ℕ} {K₀ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)} {j : ℕ} {T : Fin j → AbsorbingWords.RealHahnSeriesField κ} {N n nA : ℕ}
  {a : Fin N → AbsorbingWords.RealHahnSeriesField κ} {FF : Fin n → ParameterFamily (adjoinParams K₀ T) a}
  {ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (AbsorbingWords.RealHahnSeriesField κ) 1} {X : ChartTower p (adjoinParams K₀ T) a FF ℓA}

theorem le_adjoinParams_adjoin_gaussVariable (Y : PushedEmbedding X) : K₀ ≤ adjoinParams (adjoinParams K₀ T) ![Y.u] := le_sup_left.trans le_sup_left

theorem param_mem_adjoinParams_gaussVariable (Y : PushedEmbedding X) (i : Fin j) : T i ∈ adjoinParams (adjoinParams K₀ T) ![Y.u] :=
  (le_sup_left : adjoinParams K₀ T ≤ adjoinParams (adjoinParams K₀ T) ![Y.u]) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self K₀ T i)

theorem gaussVariable_mem_adjoinParams (Y : PushedEmbedding X) : Y.u ∈ adjoinParams (adjoinParams K₀ T) ![Y.u] := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self _ ![Y.u] 0

noncomputable abbrev baseFieldImage (Y : PushedEmbedding X) : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ) :=
  (Y.Q.comp (IntermediateField.inclusion (le_adjoinParams_adjoin_gaussVariable Y))).fieldRange

noncomputable def imageVariables (Y : PushedEmbedding X) : Fin j → AbsorbingWords.RealHahnSeriesField κ := fun i => Y.Q ⟨T i, param_mem_adjoinParams_gaussVariable Y i⟩

noncomputable def imageVariablesSnoc (Y : PushedEmbedding X) : Fin (j + 1) → AbsorbingWords.RealHahnSeriesField κ := Fin.snoc (α := fun _ => AbsorbingWords.RealHahnSeriesField κ) (imageVariables Y) Y.u

@[simp] theorem paramsWithGaussVar_last (Y : PushedEmbedding X) : imageVariablesSnoc Y (Fin.last j) = Y.u := by simp [imageVariablesSnoc]
@[simp] theorem paramsWithGaussVar_castSucc (Y : PushedEmbedding X) (i : Fin j) : imageVariablesSnoc Y i.castSucc = imageVariables Y i := by simp [imageVariablesSnoc]

theorem adjoinParams_eq_fieldRange (Y : PushedEmbedding X) : adjoinParams (baseFieldImage Y) (imageVariablesSnoc Y) = Y.Q.fieldRange := by
  apply le_antisymm
  · refine sup_le ?_ ((adjoin_le_iff).2 ?_)
    · intro z hz
      obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
      exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
    · rintro _ ⟨i, rfl⟩
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [paramsWithGaussVar_last]; exact AlgHom.mem_fieldRange.2 ⟨⟨Y.u, gaussVariable_mem_adjoinParams Y⟩, Y.Q_u _ rfl⟩
      · rw [paramsWithGaussVar_castSucc]; exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
  · intro z hz
    obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    have hadj : ∀ i, imageVariablesSnoc Y i ∈ adjoinParams (baseFieldImage Y) (imageVariablesSnoc Y) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self _ _
    have hLe : adjoinParams K₀ T ≤ adjoinParams (adjoinParams K₀ T) ![Y.u] := le_sup_left
    refine _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.AdjoinEmptyPoint.algHom_mem_of_mem_sup_adjoin Y.Q _ (adjoinParams K₀ T) (Set.range ![Y.u]) le_rfl (fun g hg => ?_)
      (fun g hg => ?_) f f.2
    · refine _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.AdjoinEmptyPoint.algHom_mem_of_mem_sup_adjoin Y.Q _ K₀ (Set.range T) (le_trans le_rfl hLe) (fun g' hg' => ?_)
        (fun g' hg' => ?_) g hg
      · refine (le_sup_left : baseFieldImage Y ≤ _) (AlgHom.mem_fieldRange.2 ⟨⟨g', hg'⟩, ?_⟩)
        show Y.Q _ = Y.Q _; congr 1
      · obtain ⟨i, hi⟩ := hg'
        have : Y.Q g' = imageVariables Y i := by
          show Y.Q _ = Y.Q _
          congr 1; exact Subtype.ext hi.symm
        rw [this, ← paramsWithGaussVar_castSucc]; exact hadj _
    · obtain ⟨i, hi⟩ := hg
      have hi0 : i = 0 := Subsingleton.elim _ _
      subst hi0
      rw [Y.Q_u g hi.symm, ← paramsWithGaussVar_last Y]; exact hadj _

theorem hasMonomialLocalUniformization_pushedField_of_tori [IsAlgClosed kk] [IsAlgClosed κ] [Fact p.Prime] [CharP kk p] (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u})
    (hDv : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _)) (Y : PushedEmbedding X) (H : PushedFamilyHypotheses K₀ T a FF ℓA X Y)
    (htor : ∀ i, ∃ Φ₁ : ParameterFamily Y.Q.fieldRange (Fin.append a Y.c), Φ₁.IsTorusAction (baseFieldImage Y) (imageVariables Y) i ∧ Φ₁.g Y.u = Y.u)
    (hτ : ∃ τ, IsPushedTorus Y τ) : HasMonomialLocalUniformization (normValuation _) Y.Q.fieldRange := by
  obtain ⟨hBig, hC⟩ := hLargeCompleteAmbientField kk gr κ p H.inf H.hahn
  haveI : IsAlgClosed gr.Eb := gr.ground.1
  have := hC
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := AbsorbingWords.hahnField_isAlgClosed κ
  have hw : ValuationCharts.GroundFields.IsGround gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _) := hBig.ground
  have hg1 : IsGaussTuple (normValuation _) Y.Q.fieldRange.val (Fin.append a Y.c) 1 := isGaussTuple_fieldRange_embedding henselianIsRestrictedPowerSeries Y H.ga
  have heq := adjoinParams_eq_fieldRange Y
  rw [← heq]
  have hess : Algebra.EssFiniteType gr.Eb (baseFieldImage Y) := by
    have := H.ess
    let Q' := Y.Q.comp (IntermediateField.inclusion (le_adjoinParams_adjoin_gaussVariable Y))
    exact Algebra.EssFiniteType.of_surjective (Q'.codRestrict (baseFieldImage Y).toSubalgebra fun x => ⟨x, rfl⟩)
      (fun ⟨z, hz⟩ => by obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hz; exact ⟨x, rfl⟩)
  have hu0 : Y.u ≠ 0 := by
    have h1 := Y.gauss.1 (Fin.castAdd _ 0)
    simp only [Fin.append_left, Matrix.cons_val_zero] at h1
    intro h0
    rw [h0, map_zero] at h1
    exact Y.ru_pos.ne h1
  have hne : ∀ i, imageVariablesSnoc Y i ≠ 0 := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [paramsWithGaussVar_last]; exact hu0
    · rw [paramsWithGaussVar_castSucc]
      refine (map_ne_zero Y.Q).2 fun h0 => H.ai.ne_zero i ?_
      have := congrArg Subtype.val h0
      simpa using this
  refine _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.AdjoinEmptyPoint.hasMonomialLocalUniformization_adjoinParams_of_isTorusAction hw (hDv kk gr κ p H.inf H.hahn) (baseFieldImage Y) (imageVariablesSnoc Y) (Fin.append a Y.c) hess hne (heq ▸ hg1) ?_
    (H.elu (Y.Q.comp (IntermediateField.inclusion (le_adjoinParams_adjoin_gaussVariable Y))))
  intro i
  refine Fin.lastCases ?_ (fun i₀ => ?_) i
  · obtain ⟨τ, ⟨hfix, l, hl⟩, -⟩ := hτ
    refine ⟨castField heq.symm τ, l, fun f hf => ?_, fun i' => ?_⟩
    · obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hf
      exact hfix _ ((le_sup_left : K₀ ≤ adjoinParams K₀ T) x.2)
    · refine Fin.lastCases ?_ (fun i'' => ?_) i'
      · rw [if_pos rfl, paramsWithGaussVar_last]; exact hl
      · rw [if_neg (Fin.castSucc_ne_last i''), paramsWithGaussVar_castSucc]
        exact hfix _ (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self K₀ T i'')
  · obtain ⟨Φ, ⟨l, hK, hT⟩, hu⟩ := htor i₀
    refine ⟨castField heq.symm Φ, l, hK, fun i' => ?_⟩
    refine Fin.lastCases ?_ (fun i'' => ?_) i'
    · rw [if_neg (Fin.castSucc_ne_last i₀).symm, paramsWithGaussVar_last]; exact hu
    · simp only [paramsWithGaussVar_castSucc, Fin.castSucc_inj]
      exact hT i''

end
end GaussVariableAdjoin
end PushedFamily
end Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
