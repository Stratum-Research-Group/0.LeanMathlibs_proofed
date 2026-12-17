import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.LetterMoveAsIsometry
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CloseAutomorphismsOfHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.DenseValueGroup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
  {k : Type u} [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem extendsCloseToIsometric_of_isLargeExtension (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (hE : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.HasMonomialLocalUniformization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) (hga : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.ExtendsCloseToIsometric X := by
  intro P hP W hW
  rw [X.close_def] at hW
  obtain ⟨hW1, hW2, hW3⟩ := hW
  have hw : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) := hB.ground
  have hK : X.C₁.R ≤ K.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) :=
    fun f hf => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₁ hf
  set PK : K →ₐ[k] Ω := P.comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.baseInclusion K a) with hPKdef
  set WR : X.C₁.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω := W.comp (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X)) with hWRdef
  have hPKn : ∀ f : K, ‖PK f‖ = ‖(f : Ω)‖ := fun f => hP _
  have hPK : ∀ f : K, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (PK f) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω f := fun f => by
    rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normValuation_apply, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normValuation_apply]; ext; exact hPKn f
  have hNear : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.IsNear (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) X.C₁
      ((PK.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp (Subalgebra.inclusion hK)) WR X.θ := by
    refine ⟨fun f => ?_, fun i f m hf hm => ?_⟩
    · have := hW1 ⟨f, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X f.2⟩
      rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normValuation_apply]; exact_mod_cast this
    · have h2 := hW2 i ⟨f, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X f.2⟩ hf
      rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normValuation_apply, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normValuation_apply]
      have hm' : ‖((PK.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp
          (Subalgebra.inclusion hK)) m‖₊ = ‖X.C₁.logScale i‖₊ := by
        have := hPKn ⟨m, hK m.2⟩
        rw [← hm]
        show ‖PK ⟨m, hK m.2⟩‖₊ = ‖(m : Ω)‖₊
        exact NNReal.eq this
      rw [hm']; exact h2
  have he := (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.expNegEpsBoundedMonotoneTendsToOne_of_isGround hw hDiv) K hE X.C₁
  have he1 : X.C₁.expNegEps ≤ 1 := he.1
  have hθ := X.θ_lt
  have hδ : X.θ < X.C₁.expNegEps ^ 2 :=
    lt_of_lt_of_le hθ (pow_le_pow_of_le_one zero_le he1 (by norm_num))
  obtain ⟨Q', hQ'1, hQ'2⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.nearPointExtendsToField_of_isGround hw hDiv K hE X.C₁ Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) PK
    ((PK.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp (Subalgebra.inclusion hK)) WR X.θ hPK
    (fun f g h => congrArg PK (Subtype.ext h : Subalgebra.inclusion hK f = g)) hNear hδ
  have hε0 : 0 < X.C₁.expNegEps := by
    by_contra h0
    have : X.C₁.expNegEps = 0 := le_antisymm (not_lt.1 h0) zero_le
    rw [this] at hθ; simp at hθ
  have hθε : X.θ < X.C₁.expNegEps :=
    lt_of_lt_of_le hθ (pow_le_of_le_one zero_le he1 (by norm_num))
  set ε : ℝ := (X.C₁.expNegEps : ℝ) with hεdef
  have hε0' : (0 : ℝ) < ε := by exact_mod_cast hε0
  have hθ' : (X.θ : ℝ) / ε < 1 := by
    rw [div_lt_one hε0']; exact_mod_cast hθε
  have hnear : ∀ f : K, ‖Q' f - PK f‖ ≤ (X.θ / ε) * ‖PK f‖ := fun f => by
    have h := hQ'2 f
    rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normValuation_apply, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normValuation_apply] at h
    have h' : ‖Q' f - PK f‖ * ε ≤ X.θ * ‖PK f‖ := by exact_mod_cast h
    rw [div_mul_eq_mul_div, le_div_iff₀ hε0']; exact h'
  have hsg : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HasSameLeadingTerms PK Q' := fun f hf => by
    have hpos : 0 < ‖PK f‖ := by rw [hPKn]; exact norm_pos_iff.2 (by simpa using hf)
    exact lt_of_le_of_lt (hnear f) (mul_lt_of_lt_one_left hpos hθ')
  have hQ'n : ∀ f : K, ‖Q' f‖ = ‖(f : Ω)‖ := fun f => by rw [hsg.norm_eq, hPKn]
  have hGP := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.isGaussTuple_comp_of_isometry (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction.mem_adjoinParams K a) hga P hP
  have hGQ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.isGaussTuple_of_hasSameLeadingTerms hsg hGP
  obtain ⟨P₁, h1, h2, h3⟩ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.exists_isometric_extension_of_isGaussTuple (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a)
    (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction.mem_adjoinParams K a) le_rfl (fun _ => one_pos) hga hQ'n hGQ
  have hP₁K : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsClose (P.comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.baseInclusion K a)) (P₁.comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.baseInclusion K a)) :=
    ⟨X.θ / ε, hθ', fun f => by
      show ‖P₁ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.baseInclusion K a f) - PK f‖ ≤ _
      rw [show P₁ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.baseInclusion K a f) = Q' f from h1 f]; exact hnear f⟩
  obtain ⟨θ'', hθ'', hfin⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions.exists_close_of_isClose_comp_baseInclusion hga (χ₁ := P) (χ₂ := P₁) hP (fun i => (h2 i).symm) hP₁K
  refine ⟨P₁, fun f => ?_, fun x hx => ?_⟩
  · have e := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.productChartRing_algHom_ext X ((P₁.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp
      (Subalgebra.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.productChartRing_firstChart_le_adjoinParams X))) W (fun g hg => ?_) (fun i => ?_)
    · exact congrArg (fun φ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω => φ f) e
    · show P₁ ⟨g, _⟩ = W ⟨g, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X hg⟩
      have := h1 ⟨g, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₁ hg⟩
      have e2 := hQ'1 ⟨g, hg⟩ ⟨g, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₁ hg⟩ rfl
      exact this.trans e2
    · show P₁ ⟨a i, _⟩ = W ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing X.C₁ i⟩
      rw [hW3 i ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing X.C₁ i⟩ rfl]
      exact h2 i
  · have hpos : 0 < ‖(x : Ω)‖ := norm_pos_iff.2 (by simpa using hx)
    rw [hP]
    exact lt_of_le_of_lt (hfin x) (mul_lt_of_lt_one_left hpos hθ'')

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions
