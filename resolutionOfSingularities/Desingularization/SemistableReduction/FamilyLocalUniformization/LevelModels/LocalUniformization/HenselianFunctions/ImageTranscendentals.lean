import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialUniformizationOfTorusAction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CompatibleFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussVariableShiftParams
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianRestrictedPowerSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.IsometricAlgEquivExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LargeCompleteHahnField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnFieldAlgClosed
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.HahnEmbedding
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace CompatibleFamilies
namespace ImageTranscendentals

section
variable {kk : Type u} [Field kk] {gr : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {κ : Type u} [Field κ] [Algebra kk κ] [Algebra gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)]
variable {p : ℕ} {K₀ : IntermediateField gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)} {j : ℕ} {T : Fin j → Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T)) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a FF ℓA}

theorem base_le_adjoinParams_gaussVariable (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : K₀ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u] := le_sup_left.trans le_sup_left

theorem param_mem_adjoinParams_gaussVariable (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (i : Fin j) : T i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u] :=
  (le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u]) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self K₀ T i)

theorem gaussVariable_mem_adjoinParams (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Y.u ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u] := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self _ ![Y.u] 0

noncomputable abbrev baseFieldImage (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : IntermediateField gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) :=
  (Y.Q.comp (IntermediateField.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.base_le_adjoinParams_gaussVariable Y))).fieldRange

noncomputable def imageTranscendentals (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Fin j → Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ := fun i => Y.Q ⟨T i, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.param_mem_adjoinParams_gaussVariable Y i⟩

noncomputable def imageTranscendentalsSnoc (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Fin (j + 1) → Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ := Fin.snoc (α := fun _ => Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentals Y) Y.u

@[simp] theorem imageTranscendentalsSnoc_last (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentalsSnoc Y (Fin.last j) = Y.u := by simp [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentalsSnoc]
@[simp] theorem imageTranscendentalsSnoc_castSucc (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (i : Fin j) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentalsSnoc Y i.castSucc = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentals Y i := by simp [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentalsSnoc]

theorem adjoinParams_imageTranscendentalsSnoc_eq_fieldRange (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.baseFieldImage Y) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentalsSnoc Y) = Y.Q.fieldRange := by
  apply le_antisymm
  · refine sup_le ?_ ((adjoin_le_iff).2 ?_)
    · intro z hz
      obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
      exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
    · rintro _ ⟨i, rfl⟩
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentalsSnoc_last]; exact AlgHom.mem_fieldRange.2 ⟨⟨Y.u, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.gaussVariable_mem_adjoinParams Y⟩, Y.Q_u _ rfl⟩
      · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentalsSnoc_castSucc]; exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
  · intro z hz
    obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    have hadj : ∀ i, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentalsSnoc Y i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.baseFieldImage Y) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentalsSnoc Y) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self _ _
    have hLe : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u] := le_sup_left
    refine _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.AdjoinEmptyPoint.algHom_mem_of_mem_sup_adjoin Y.Q _ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) (Set.range ![Y.u]) le_rfl (fun g hg => ?_)
      (fun g hg => ?_) f f.2
    · refine _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.AdjoinEmptyPoint.algHom_mem_of_mem_sup_adjoin Y.Q _ K₀ (Set.range T) (le_trans le_rfl hLe) (fun g' hg' => ?_)
        (fun g' hg' => ?_) g hg
      · refine (le_sup_left : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.baseFieldImage Y ≤ _) (AlgHom.mem_fieldRange.2 ⟨⟨g', hg'⟩, ?_⟩)
        show Y.Q _ = Y.Q _
        congr 1
      · obtain ⟨i, hi⟩ := hg'
        have : Y.Q g' = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentals Y i := by
          show Y.Q _ = Y.Q _
          congr 1
          exact Subtype.ext hi.symm
        rw [this, ← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentalsSnoc_castSucc]
        exact hadj _
    · obtain ⟨i, hi⟩ := hg
      have hi0 : i = 0 := Subsingleton.elim _ _
      subst hi0
      rw [Y.Q_u g hi.symm, ← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentalsSnoc_last Y]
      exact hadj _

def castField {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {L L' : IntermediateField k Ω}
    (h : L = L') {M : ℕ} {b : Fin M → Ω} (Φ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily L b) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily L' b where
  g := Φ.g
  iso := Φ.iso
  map_param := Φ.map_param
  hens_eq := by cases h; exact Φ.hens_eq

theorem hasMonomialLocalUniformization_fieldRange_embedding [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField kk] [IsAlgClosed κ] [Fact p.Prime] [CharP kk p] (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u})
    (hDv : Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _)) (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (H : _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.StandingHypotheses K₀ T a FF ℓA X Y)
    (htor : ∀ i, ∃ Φ₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily Y.Q.fieldRange (Fin.append a Y.c), Φ₁.IsTorusAction (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.baseFieldImage Y) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentals Y) i ∧ Φ₁.g Y.u = Y.u)
    (hτ : ∃ τ, _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsAdmissibleTorus Y τ) : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.HasMonomialLocalUniformization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) Y.Q.fieldRange := by
  obtain ⟨hBig, hC⟩ := hHahnFieldIsLargeAndComplete kk gr κ p H.inf H.hahn
  haveI : IsAlgClosed gr.Eb := gr.ground.1
  have := hC
  have : IsAlgClosed (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
  have hw : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) := hBig.ground
  have hg1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) Y.Q.fieldRange.val (Fin.append a Y.c) 1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.isGaussTuple_fieldRange_embedding Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.henselianIsRestrictedPowerSeries Y H.ga
  have heq := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.adjoinParams_imageTranscendentalsSnoc_eq_fieldRange Y
  rw [← heq]
  have hess : Algebra.EssFiniteType gr.Eb (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.baseFieldImage Y) := by
    have := H.ess
    let Q' := Y.Q.comp (IntermediateField.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.base_le_adjoinParams_gaussVariable Y))
    exact Algebra.EssFiniteType.of_surjective (Q'.codRestrict (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.baseFieldImage Y).toSubalgebra fun x => ⟨x, rfl⟩)
      (fun ⟨z, hz⟩ => by obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hz; exact ⟨x, rfl⟩)
  have hu0 : Y.u ≠ 0 := by
    have h1 := Y.gauss.1 (Fin.castAdd _ 0)
    simp only [Fin.append_left, Matrix.cons_val_zero] at h1
    intro h0
    rw [h0, map_zero] at h1
    exact Y.ru_pos.ne h1
  have hne : ∀ i, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentalsSnoc Y i ≠ 0 := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentalsSnoc_last]; exact hu0
    · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentalsSnoc_castSucc]
      refine (map_ne_zero Y.Q).2 fun h0 => H.ai.ne_zero i ?_
      have := congrArg Subtype.val h0
      simpa using this
  refine _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.AdjoinEmptyPoint.hasMonomialLocalUniformization_adjoinParams_of_isTorusAction hw (hDv kk gr κ p H.inf H.hahn) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.baseFieldImage Y) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentalsSnoc Y) (Fin.append a Y.c) hess hne (heq ▸ hg1) ?_
    (H.elu (Y.Q.comp (IntermediateField.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.base_le_adjoinParams_gaussVariable Y))))
  intro i
  refine Fin.lastCases ?_ (fun i₀ => ?_) i
  · obtain ⟨τ, ⟨hfix, l, hl⟩, -⟩ := hτ
    refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.castField heq.symm τ, l, fun f hf => ?_, fun i' => ?_⟩
    · obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hf
      exact hfix _ ((le_sup_left : K₀ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) x.2)
    · refine Fin.lastCases ?_ (fun i'' => ?_) i'
      · rw [if_pos rfl, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentalsSnoc_last]; exact hl
      · rw [if_neg (Fin.castSucc_ne_last i''), Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentalsSnoc_castSucc]
        exact hfix _ (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self K₀ T i'')
  · obtain ⟨Φ, ⟨l, hK, hT⟩, hu⟩ := htor i₀
    refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.castField heq.symm Φ, l, hK, fun i' => ?_⟩
    refine Fin.lastCases ?_ (fun i'' => ?_) i'
    · rw [if_neg (Fin.castSucc_ne_last i₀).symm, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentalsSnoc_last]; exact hu
    · simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentalsSnoc_castSucc, Fin.castSucc_inj]
      exact hT i''

end
end ImageTranscendentals
end CompatibleFamilies
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
