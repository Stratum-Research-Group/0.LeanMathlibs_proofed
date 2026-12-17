import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.GroupLawOfThetaAdditivity
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.AdmissibleTorusExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationMaps
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.HenselizationImmediate
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnFieldAlgClosed
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CompatibleFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LargeCompleteHahnField
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

section
variable {kk : Type u} [Field kk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField kk] {gr : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {κ : Type u} [Field κ] [Algebra kk κ] [IsAlgClosed κ]
  [Algebra gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)] {p : ℕ} [Fact p.Prime] [CharP kk p]
variable {K₀ : IntermediateField gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)} {j : ℕ} {T : Fin j → Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T)) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a FF ℓA}

theorem exists_isAdmissibleTheta (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u}) (hN1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaNearPushedPointUnderHypotheses.{u}) (hN2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaAdditivityUnderHypotheses.{u}) (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (h : _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.StandingHypotheses K₀ T a FF ℓA X Y) :
    ∃ Θp : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily Y.Q.fieldRange (Fin.append a Y.c), _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsAdmissibleTheta Y Θp := by
  classical
  obtain ⟨hBig, hC⟩ := hHahnFieldIsLargeAndComplete kk gr κ p h.inf h.hahn
  haveI : IsAlgClosed gr.Eb := gr.ground.1
  have := hC
  have hAC : IsAlgClosed (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
  have hw := hBig.ground
  have hHenselizationImmediate : Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationIsImmediateField gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)) := Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.henselizationIsImmediateField_of_isAdmissibleBase (Or.inr hw)
  have hKess : Algebra.EssFiniteType gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) := by
    have h0 := h.ess
    rw [IntermediateField.essFiniteType_iff] at h0 ⊢
    obtain ⟨t0, ht0⟩ := h0
    refine ⟨t0 ∪ Finset.univ.image T, ?_⟩
    rw [Finset.coe_union, adjoin_union, ht0, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hY1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaNearPushedPoint Y := hN1 kk gr κ p h.inf h.hahn K₀ j T N n nA a FF ℓA X Y h
  have hY2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaAdditivity Y := hN2 kk gr κ p h.inf h.hahn K₀ j T N n nA a FF ℓA X Y h
  have hcn : ∀ i, ‖Y.c i‖ ≤ 1 := fun i => (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.norm_shiftVar Y i).le
  obtain ⟨ϑ, g, hϑR, hϑn, hϑa, hgi, hgq, hgu, hga, hgc⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.exists_isometric_algEquiv_extending_theta hBig Y h.preserves_center_lowers_corank h.moves_points_over_valuation hY1 h.ga hKess
  have hinv := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.thetaPushOnChart_inverse_apply_eq Y h.preserves_center_lowers_corank h.ga (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.norm_shiftVar Y) (P := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y) (ϑ := ϑ)
    ⟨fun _ => rfl, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.isGaussTuple_restrictedPoint Y h.ga⟩ ⟨hϑn, hϑa⟩ hϑR
  have hsymm : ∀ b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁, g.symm (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y b) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.thetaPushOnChart X false (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y) Y.u Y.c b := fun b => by
    have e1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.map_thetaPushOnChart_of_isometry Y h.preserves_center_lowers_corank false g hgi (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y) ϑ (fun _ => rfl) Y.c Y.c hcn hgq hgc hgu b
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
  set M' := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c) with hM'
  obtain ⟨E, hE⟩ := (hHenselizationImmediate M').1
  have hEM : ∀ z, z ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) M' ↔ z ∈ E := fun z => by rw [← SetLike.mem_coe, hE]
  have hsub : ∀ z ∈ M', z ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) M' := fun z hz => (hHenselizationImmediate M').2.1 hz
  have hQM : ∀ r : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y r ∈ M' := fun r =>
    (le_sup_left : Y.Q.fieldRange ≤ M') (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.restrictedPoint_mem_fieldRange Y r)
  have hcM : ∀ i, Y.c i ∈ M' := fun i => by
    have := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self Y.Q.fieldRange (Fin.append a Y.c) (Fin.natAdd N i)
    rwa [Fin.append_right] at this
  have huM : Y.u ∈ M' := (le_sup_left : Y.Q.fieldRange ≤ M') (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.gaussVariable_mem_fieldRange Y)
  have hmap : ∀ (j' : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ ≃ₐ[gr.Eb] Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) (bb : Bool),
      (∀ b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁, j' (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y b) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.thetaPushOnChart X bb (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y) Y.u Y.c b) → j' Y.u = Y.u →
      (∀ i, j' (Fin.append a Y.c i) = Fin.append a Y.c i) → ∀ x ∈ M', j' x ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) M' := by
    intro j' bb hj' hu' hA
    have hth : ∀ b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.thetaPushOnChart X bb (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y) Y.u Y.c b ∈ E := fun b => (hEM _).1
      (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.thetaPushOnChart_mem_henselization hw Y h.preserves_center_lowers_corank bb (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y) (fun _ => rfl) Y.c hcn M' hQM hcM huM b)
    have hK : ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.baseFieldImage Y, j' f ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) M' := by
      intro f hf
      obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 hf
      obtain ⟨b₁, b₂, rfl⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.exists_eq_div_chartSubring X.C₁ y
      change j' (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y ((b₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) / b₂)) ∈ _
      rw [map_div₀, map_div₀, hj', hj', hEM]
      exact E.div_mem (hth b₁) (hth b₂)
    have hL : ∀ f ∈ Y.Q.fieldRange, j' f ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) M' := by
      intro f hf
      rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.adjoinParams_gaussVariable_eq_fieldRange Y] at hf
      refine Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts.adjoinParams_map_mem_henselization hHenselizationImmediate j' (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.baseFieldImage Y) M' ![Y.u] hK (fun i => ?_) f hf
      have : i = 0 := Subsingleton.elim _ _
      subst this
      show j' Y.u ∈ _
      rw [hu']; exact hsub _ huM
    exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts.adjoinParams_map_mem_henselization hHenselizationImmediate j' Y.Q.fieldRange M' (Fin.append a Y.c) hL
      (fun i => by rw [hA]; exact hsub _ (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self _ _ i))
  have hgM := hmap g true (fun b => (hgq b).trans (hϑR b)) hgu hgA
  have hgsM := hmap g.symm false hsymm hgus hgAs
  have hens_eq : g '' Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) M' = Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) M' := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts.map_mem_henselization_of_mem_henselization hHenselizationImmediate g hgi M' M' hgM hz
    · intro z hz
      exact ⟨g.symm z, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts.map_mem_henselization_of_mem_henselization hHenselizationImmediate g.symm hgis M' M' hgsM hz, g.apply_symm_apply z⟩
  let Θp : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily Y.Q.fieldRange (Fin.append a Y.c) :=
    { g := g, iso := hgi, map_param := hgA, hens_eq := hens_eq }
  refine ⟨Θp, hgu, fun π hπ b f hf => ?_, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.hasGroupLaw_of_thetaAdditivity Y h.preserves_center_lowers_corank hY2 ϑ hϑR hϑn Θp hgq hgu⟩
  have hπe : π = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) :=
    RingHom.ext fun r => hπ r (IntermediateField.inclusion le_sup_left (r : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T))
      (by rw [IntermediateField.coe_inclusion])
  subst hπe
  have hfe : f = IntermediateField.inclusion le_sup_left (b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) :=
    Subtype.ext (hf.trans (by rw [IntermediateField.coe_inclusion]))
  subst hfe
  exact ⟨(hgq b).trans (hϑR b), hsymm b⟩

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
