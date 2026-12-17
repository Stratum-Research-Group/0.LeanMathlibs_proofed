import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GroupLawOfThetaAdditivity
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdmissibleTorusExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationMaps
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.HenselizationImmediate
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnFieldAlgClosed
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TorusOfParameter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ThetaHypotheses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LargeAndComplete
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SpecializationLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open IntermediateField
open MvPolynomial
open Set
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.PushedFamily

open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField AbsorbingWords.hahnField_isAlgClosed
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

section

variable {kk : Type u} [Field kk] [IsAlgClosed kk] {gr : Desingularization.SemistableReduction.LevelIdeals.RankOneBase kk} [Desingularization.SemistableReduction.LevelIdeals.MixedCharGround gr] {κ : Type u} [Field κ] [TeichmullerSeries.Parameters κ] [Algebra kk κ] [IsAlgClosed κ]
  [Algebra gr.Eb (OfResidueField κ)] {p : ℕ} [Fact p.Prime] [CharP kk p]
variable {K₀ : IntermediateField gr.Eb (OfResidueField κ)} {j : ℕ} {T : Fin j → OfResidueField κ} {N n nA : ℕ}
  {a : Fin N → OfResidueField κ} {FF : Fin n → ParameterFamily (adjoinParams K₀ T) a}
  {ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (OfResidueField κ) 1} {X : ChartTower p (adjoinParams K₀ T) a FF ℓA}

theorem exists_isThetaPlus (hLargeAndComplete : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsLargeAndComplete.{u}) (hN1 : Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.PushedFamily.ThetaNearOfHypotheses.{u})
    (hN2 : Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.PushedFamily.ThetaAddOfHypotheses.{u}) (Y : PushedEmbedding X)
    (h : Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.PushedFamily.PushHypotheses K₀ T a FF ℓA X Y) :
    ∃ Θp : ParameterFamily Y.Q.fieldRange (Fin.append a Y.c), Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.PushedFamily.IsThetaPlus Y Θp := by
  classical
  obtain ⟨hBig, hC⟩ := hLargeAndComplete kk gr κ p h.inf h.hahn
  haveI : IsAlgClosed gr.Eb := gr.ground.1
  have := hC
  have hAC : IsAlgClosed (OfResidueField κ) := LetterWord.ofResidueFieldIsAlgClosed κ
  have hw := hBig.ground
  have hHenselizationImmediate : HenselianValuations.HenselizationIsImmediateField gr.Eb (OfResidueField κ) (normValuation (OfResidueField κ)) := HenselianValuations.henselizationIsImmediateField_of_isAdmissibleBase (Or.inr hw)
  have hKess : Algebra.EssFiniteType gr.Eb (adjoinParams K₀ T) := by
    have h0 := h.ess
    rw [IntermediateField.essFiniteType_iff] at h0 ⊢
    obtain ⟨t0, ht0⟩ := h0
    refine ⟨t0 ∪ Finset.univ.image T, ?_⟩
    rw [Finset.coe_union, adjoin_union, ht0, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hY1 : ThetaNearPushedPoint Y := hN1 kk gr κ p h.inf h.hahn K₀ j T N n nA a FF ℓA X Y h
  have hY2 : ThetaAdditivity Y := hN2 kk gr κ p h.inf h.hahn K₀ j T N n nA a FF ℓA X Y h
  have hcn : ∀ i, ‖Y.c i‖ ≤ 1 := fun i => (ThetaPushOnChart.norm_shiftVar Y i).le
  obtain ⟨ϑ, g, hϑR, hϑn, hϑa, hgi, hgq, hgu, hga, hgc⟩ := ThetaPushOnChart.exists_isometric_algEquiv_extending_theta hBig Y h.preserves_center_lowers_corank h.moves_points_over_valuation hY1 h.ga hKess
  have hinv := ThetaPushOnChart.thetaPushOnChart_inverse_apply_eq Y h.preserves_center_lowers_corank h.ga (ThetaPushOnChart.norm_shiftVar Y) (P := restrictedPoint Y) (ϑ := ϑ)
    ⟨fun _ => rfl, ThetaPushOnChart.isGaussTuple_restrictedPoint Y h.ga⟩ ⟨hϑn, hϑa⟩ hϑR
  have hsymm : ∀ b : chartSubring X.C₁, g.symm (restrictedPoint Y b) = thetaPushOnChart X false (restrictedPoint Y) Y.u Y.c b := fun b => by
    have e1 := ThetaPushOnChart.map_thetaPushOnChart_of_isometry Y h.preserves_center_lowers_corank false g hgi (restrictedPoint Y) ϑ (fun _ => rfl) Y.c Y.c hcn hgq hgc hgu b
    rw [← hinv b, ← e1, AlgEquiv.symm_apply_apply]
  have hgA : ∀ i, g (Fin.append a Y.c i) = Fin.append a Y.c i := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact hga i
    · rw [Fin.append_right]; exact hgc i
  have hgAs : ∀ i, g.symm (Fin.append a Y.c i) = Fin.append a Y.c i := fun i => by
    conv_lhs => rw [← hgA i]
    exact g.symm_apply_apply _
  have hgus : g.symm Y.u = Y.u := by conv_lhs => rw [← hgu]; exact g.symm_apply_apply _
  have hgis : ∀ z, ‖g.symm z‖ = ‖z‖ := fun z => by rw [← hgi (g.symm z), g.apply_symm_apply]
  set M' := adjoinParams Y.Q.fieldRange (Fin.append a Y.c) with hM'
  obtain ⟨E, hE⟩ := (hHenselizationImmediate M').1
  have hEM : ∀ z, z ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (normValuation _) M' ↔ z ∈ E := fun z => by rw [← SetLike.mem_coe, hE]
  have hsub : ∀ z ∈ M', z ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (normValuation _) M' := fun z hz => (hHenselizationImmediate M').2.1 hz
  have hQM : ∀ r : adjoinParams K₀ T, restrictedPoint Y r ∈ M' := fun r =>
    (le_sup_left : Y.Q.fieldRange ≤ M') (ThetaPushOnChart.restrictedPoint_mem_fieldRange Y r)
  have hcM : ∀ i, Y.c i ∈ M' := fun i => by
    have := mem_sup_adjoin_range_self Y.Q.fieldRange (Fin.append a Y.c) (Fin.natAdd N i)
    rwa [Fin.append_right] at this
  have huM : Y.u ∈ M' := (le_sup_left : Y.Q.fieldRange ≤ M') (ThetaPushOnChart.gaussVariable_mem_fieldRange Y)
  have hmap : ∀ (j' : OfResidueField κ ≃ₐ[gr.Eb] OfResidueField κ) (bb : Bool),
      (∀ b : chartSubring X.C₁, j' (restrictedPoint Y b) = thetaPushOnChart X bb (restrictedPoint Y) Y.u Y.c b) → j' Y.u = Y.u →
      (∀ i, j' (Fin.append a Y.c i) = Fin.append a Y.c i) → ∀ x ∈ M', j' x ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (normValuation _) M' := by
    intro j' bb hj' hu' hA
    have hth : ∀ b : chartSubring X.C₁, thetaPushOnChart X bb (restrictedPoint Y) Y.u Y.c b ∈ E := fun b => (hEM _).1
      (ThetaPushOnChart.thetaPushOnChart_mem_henselization hw Y h.preserves_center_lowers_corank bb (restrictedPoint Y) (fun _ => rfl) Y.c hcn M' hQM hcM huM b)
    have hK : ∀ f ∈ ThetaPushOnChart.baseFieldImage Y, j' f ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (normValuation _) M' := by
      intro f hf
      obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 hf
      obtain ⟨b₁, b₂, rfl⟩ := ThetaPushOnChart.exists_eq_div_chartSubring X.C₁ y
      change j' (restrictedPoint Y ((b₁ : adjoinParams K₀ T) / b₂)) ∈ _
      rw [map_div₀, map_div₀, hj', hj', hEM]
      exact E.div_mem (hth b₁) (hth b₂)
    have hL : ∀ f ∈ Y.Q.fieldRange, j' f ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (normValuation _) M' := by
      intro f hf
      rw [← ThetaPushOnChart.adjoinParams_gaussVariable_eq_fieldRange Y] at hf
      refine EventuallyOnCharts.adjoinParams_map_mem_henselization hHenselizationImmediate j' (ThetaPushOnChart.baseFieldImage Y) M' ![Y.u] hK (fun i => ?_) f hf
      have : i = 0 := Subsingleton.elim _ _
      subst this
      show j' Y.u ∈ _
      rw [hu']; exact hsub _ huM
    exact EventuallyOnCharts.adjoinParams_map_mem_henselization hHenselizationImmediate j' Y.Q.fieldRange M' (Fin.append a Y.c) hL
      (fun i => by rw [hA]; exact hsub _ (mem_sup_adjoin_range_self _ _ i))
  have hgM := hmap g true (fun b => (hgq b).trans (hϑR b)) hgu hgA
  have hgsM := hmap g.symm false hsymm hgus hgAs
  have hens_eq : g '' Desingularization.SemistableReduction.TerminalPresentations.henselization (normValuation _) M' = Desingularization.SemistableReduction.TerminalPresentations.henselization (normValuation _) M' := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact EventuallyOnCharts.map_mem_henselization_of_mem_henselization hHenselizationImmediate g hgi M' M' hgM hz
    · intro z hz
      exact ⟨g.symm z, EventuallyOnCharts.map_mem_henselization_of_mem_henselization hHenselizationImmediate g.symm hgis M' M' hgsM hz, g.apply_symm_apply z⟩
  let Θp : ParameterFamily Y.Q.fieldRange (Fin.append a Y.c) :=
    { g := g, iso := hgi, map_param := hgA, hens_eq := hens_eq }
  refine ⟨Θp, hgu, fun π hπ b f hf => ?_, ThetaPushOnChart.hasGroupLaw_of_thetaAdditivity Y h.preserves_center_lowers_corank hY2 ϑ hϑR hϑn Θp hgq hgu⟩
  have hπe : π = restrictPoint (restrictedPoint Y) (chartSubring X.C₂) :=
    RingHom.ext fun r => hπ r (IntermediateField.inclusion le_sup_left (r : adjoinParams K₀ T))
      (by rw [IntermediateField.coe_inclusion])
  subst hπe
  have hfe : f = IntermediateField.inclusion le_sup_left (b : adjoinParams K₀ T) :=
    Subtype.ext (hf.trans (by rw [IntermediateField.coe_inclusion]))
  subst hfe
  exact ⟨(hgq b).trans (hϑR b), hsymm b⟩

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.PushedFamily
