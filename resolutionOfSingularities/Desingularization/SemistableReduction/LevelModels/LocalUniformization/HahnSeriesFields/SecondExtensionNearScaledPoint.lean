import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ResidueTrdegAttained
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.SecondExtensionAtScaledPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LogScale
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueTrdegBound
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem apply_eq_secondExtensionAtScaledPoint_of_isSpecialization {Z : LaterGaussExtension Y} {j : Fin Z.m} {c : Fin X.e → Polynomial k} {ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω}
    (h : IsSpecialization Z j c ϑ) (b : chartSubring X.C₁) (f : adjoinParams (adjoinParams K ![Y.u]) Z.b) (hf : (f : Ω) = ((b : K) : Ω)) :
    ϑ f = SurfaceSubstitution.secondExtensionAtScaledPoint Y (evalConstantsAtRatio Z j c) b := by
  rw [h.2.2.1 (restrictPoint K.val (chartSubring X.C₂)) (fun _ => rfl) b f hf]
  rfl

theorem norm_secondScale_mul_div_radiusVar_le_one (Y : PushedValuationData X) (w : Fin X.e → Ω) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ∀ i, ‖((X.ν₂ : K) : Ω) * (w i / Y.u)‖ ≤ 1 := fun i => by
  have e : ((X.ν₂ : K) : Ω) * (w i / Y.u) = w i * SurfaceSubstitution.secondScaleRatio Y := by
    simp only [SurfaceSubstitution.secondScaleRatio]
    ring
  rw [e, norm_mul]
  exact mul_le_one₀ (hw i) (norm_nonneg _) (SurfaceSubstitution.norm_secondScaleRatio_le_one Y)

theorem norm_secondExtensionAtScaledPoint_sub_lt_one [CompleteSpace Ω] (w : Fin X.e → Ω) (hw : ∀ i, ‖w i‖ ≤ 1)
    (b : chartSubring X.C₁) : ‖SurfaceSubstitution.secondExtensionAtScaledPoint Y w b - ((b : K) : Ω)‖ < 1 := by
  have hf := (X.h₂ true).hf b (SurfaceSubstitution.liftToSecondChart X b) rfl
  have := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hf _ (PushedEmbedding.isAdmissiblePoint_evalPoint_of_norm_le_one X.C₂ (norm_secondScale_mul_div_radiusVar_le_one Y w hw))).1
  simpa [SurfaceSubstitution.secondExtensionAtScaledPoint, evalPoint, PushedEmbedding.restrictPoint_apply, SurfaceSubstitution.liftToSecondChart] using this

theorem exists_secondExtensionAtScaledPoint_eq_mul_of_isMonomial [CompleteSpace Ω] (w : Fin X.e → Ω) (hw : ∀ i, ‖w i‖ ≤ 1)
    (b : chartSubring X.C₁) (hb : X.C₁.IsMonomial ((b : K) : Ω)) :
    ∃ y : Ω, ‖y - 1‖ < 1 ∧ SurfaceSubstitution.secondExtensionAtScaledPoint Y w b = ((b : K) : Ω) * y := by
  obtain ⟨y, hy, hT⟩ := (X.h₂ true).unit b (SurfaceSubstitution.liftToSecondChart X b) rfl hb
  have hadm := PushedEmbedding.isAdmissiblePoint_evalPoint_of_norm_le_one X.C₂ (norm_secondScale_mul_div_radiusVar_le_one Y w hw)
  refine ⟨y _, by simpa using (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hy _ hadm).1, ?_⟩
  simp only [SurfaceSubstitution.secondExtensionAtScaledPoint]
  rw [hT _ hadm]
  simp [evalPoint, PushedEmbedding.restrictPoint_apply, SurfaceSubstitution.liftToSecondChart]

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueTrdegBound
