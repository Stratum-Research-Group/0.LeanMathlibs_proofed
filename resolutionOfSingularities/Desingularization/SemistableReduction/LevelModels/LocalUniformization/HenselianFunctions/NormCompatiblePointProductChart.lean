import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.UniformClosenessNearPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ThetaNearPushedEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartRingPolynomialValues
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CompatibleExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FourthChartRestriction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.UniformlyCloseInHahnField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem level_antitone (X : ChartTower p K a FF ℓA) {l l' : ℕ} (h : l ≤ l') : X.Lev l' ⊆ X.Lev l := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (X.lev_anti _).trans ih

theorem productChartRing_mono {C C' : ValuationChart (normValuation Ω) K} (h : C.R ≤ C'.R) : productChartRing C a ≤ productChartRing C' a := by
  rintro z ⟨g, hg, h', hh, h1, rfl⟩
  exact ⟨g, sup_le_sup_right h _ hg, h', sup_le_sup_right h _ hh, h1, rfl⟩

theorem ring_le_productChartRing (C : ValuationChart (normValuation Ω) K) : C.R ≤ productChartRing C a := fun f hf =>
  ⟨f, (le_sup_left : C.R ≤ C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (range a)) hf, 1, Subalgebra.one_mem _, by simp, by simp⟩

structure IsNormCompatiblePoint (Y : PushedEmbedding X) (P : K →ₐ[k] Ω) : Prop where
  norm : ∀ f, ‖P f‖ = ‖restrictedPoint Y f‖
  gauss : IsGaussTuple (normValuation Ω) P a 1

theorem norm_apply_of_isNormCompatiblePoint_of_mem_ring (Y : PushedEmbedding X) (hF : PreservesCenterAndLowersCorank Y) {P : K →ₐ[k] Ω} (hP : IsNormCompatiblePoint Y P) (f : K) (hf : (f : Ω) ∈ X.C₂.R) :
    ‖P f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖P f‖ < 1) ∧ (‖(f : Ω)‖ = 1 → ‖P f‖ = 1) := by
  rw [hP.norm]
  have h := hF.1 (IntermediateField.inclusion le_sup_left f) (secondChart_ring_le_thirdChart_ring X hf)
  refine ⟨h.1, h.2.1, fun h1 => ?_⟩
  have := h.2.2
  rw [← h1]; exact norm_eq_of_norm_sub_lt (by rw [h1]; exact this)

theorem norm_apply_eq_norm_boundaryCoord (Y : PushedEmbedding X) (hF : PreservesCenterAndLowersCorank Y) {P : K →ₐ[k] Ω} (hP : IsNormCompatiblePoint Y P) (i : Fin X.C₂.r) (f : K)
    (hf : (f : Ω) = X.C₂.x i) : ‖P f‖ = ‖X.C₂.x i‖ := by
  rw [hP.norm]
  have hx3 : ∀ i, ‖restrictedPoint Y ⟨X.C₃.x i, X.C₃.mem_field_of_mem_ring (X.C₃.x_mem i).1⟩‖ = ‖X.C₃.x i‖ := fun i =>
    hF.2.1 i _ rfl
  have e : f = ⟨X.C₂.x i, X.C₂.mem_field_of_mem_ring (X.C₂.x_mem i).1⟩ := Subtype.ext hf
  rw [e]
  exact norm_restrictedPoint_of_isMonomial Y hF X.C₃ le_rfl hx3 _ ((X.h₃ true).le.2 i)

theorem exists_point_productChartRing_of_isNormCompatiblePoint (Y : PushedEmbedding X) (hF : PreservesCenterAndLowersCorank Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1) {P : K →ₐ[k] Ω}
    (hP : IsNormCompatiblePoint Y P) : ∃ π : productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π ∧
      (∀ (z : productChartRing X.C₂ a) (f : K), (z : Ω) = f → π z = P f) ∧ ∀ i (z : productChartRing X.C₂ a), (z : Ω) = a i → π z = a i := by
  obtain ⟨Pa, h1, h2⟩ := exists_extension_adjoinParams_of_isGaussTuple P hga hP.gauss
  refine ⟨(Pa.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp (Subalgebra.inclusion (productChartRing_le_adjoinParams X.C₂)),
    isCentredPoint_restrict_productChartRing X.C₂ P (norm_apply_of_isNormCompatiblePoint_of_mem_ring Y hF hP) (norm_apply_eq_norm_boundaryCoord Y hF hP) hga hP.gauss Pa h1 h2, fun z f hz => ?_, fun i z hz => ?_⟩
  · rw [← h1 f]
    show Pa (Subalgebra.inclusion (productChartRing_le_adjoinParams X.C₂) z) = Pa (IntermediateField.inclusion le_sup_left f)
    exact congrArg Pa (Subtype.ext hz)
  · rw [← h2 i]
    show Pa (Subalgebra.inclusion (productChartRing_le_adjoinParams X.C₂) z) = Pa ⟨a i, mem_sup_adjoin_range_self K a i⟩
    exact congrArg Pa (Subtype.ext hz)

theorem isCentredPoint_productChartRing_val (hga : IsGaussTuple (normValuation Ω) K.val a 1) : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x (productChartRing X.C₂ a).val := by
  have h := isCentredPoint_restrict_productChartRing X.C₂ K.val (fun f hf => by
      have h0 : ‖((f : K) : Ω)‖₊ ≤ 1 := X.C₂.valuation_le_one hf
      refine ⟨by exact_mod_cast h0, id, id⟩) (fun i f hf => by simp [hf])
    hga hga (adjoinParams K a).val (fun _ => rfl) (fun _ => rfl)
  exact h

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.UniformlyCloseInHahnField
