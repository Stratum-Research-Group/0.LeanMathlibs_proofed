import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.RestrictToBase
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.CompatibleFamilyMap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem secondChart_sup_adjoin_le_adjoinParams (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) : X.C₂.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range a) ≤ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) :=
  sup_le (fun f hf => (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₂ hf))
    (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams i))

theorem productChartRing_le_adjoinParams (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a ≤ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) := by
  rintro _ ⟨g, hg, h, hh, -, rfl⟩
  exact (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a).div_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.secondChart_sup_adjoin_le_adjoinParams X hg) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.secondChart_sup_adjoin_le_adjoinParams X hh)

theorem norm_eq_one_of_normValuation_eq_one {h : Ω} (h1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω h = 1) : ‖h‖ = 1 := by
  have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h1
  simpa [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation, NormedField.valuation_apply] using this

theorem isCentredPoint_extension_productChartRing (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hY : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PreservesCenterAndLowersCorank Y) (hg1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hga : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1) (Qa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a →ₐ[k] Ω)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.evalTupleHom le_sup_left Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams q) = eval₂ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y : K →+* Ω) a q) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a) ![] ((Qa.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp (Subalgebra.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.productChartRing_le_adjoinParams X))) := by
  refine ⟨fun f => ?_, fun i => Fin.elim0 i⟩
  obtain ⟨g, hg, h, hh, h1, hf⟩ := f.2
  have hgA := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.secondChart_sup_adjoin_le_adjoinParams X hg
  have hhA := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.secondChart_sup_adjoin_le_adjoinParams X hh
  have e : (Subalgebra.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.productChartRing_le_adjoinParams X) f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) = (⟨g, hgA⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) / (⟨h, hhA⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) := Subtype.ext (by
    simp only [Subalgebra.coe_inclusion]; rw [hf]; rfl)
  have Ng := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_extension_le_one_of_mem_secondChart_sup_adjoin Y hY hg1 hga Qa hQa ⟨g, hgA⟩ hg
  have Nh := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_extension_le_one_of_mem_secondChart_sup_adjoin Y hY hg1 hga Qa hQa ⟨h, hhA⟩ hh
  have hh1 : ‖h‖ = 1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_eq_one_of_normValuation_eq_one h1
  have hQh : ‖Qa ⟨h, hhA⟩‖ = 1 := Nh.2.2 hh1
  have e' : ((Qa.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp (Subalgebra.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.productChartRing_le_adjoinParams X))) f = Qa ⟨g, hgA⟩ / Qa ⟨h, hhA⟩ := by
    show Qa (Subalgebra.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.productChartRing_le_adjoinParams X) f) = _
    rw [e, map_div₀]
  rw [e', norm_div, hQh, div_one]
  refine ⟨Ng.1, fun hlt => Ng.2.1 ?_⟩
  have : ‖(f : Ω)‖ = ‖g‖ := by rw [hf, norm_div, hh1, div_one]
  rw [← this]; exact hlt

theorem norm_restrictToBase_boundaryCoord (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hY : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PreservesCenterAndLowersCorank Y) (i : Fin X.C₂.r) (f : K) (hf : (f : Ω) = X.C₂.x i) :
    ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y f‖ = ‖(f : Ω)‖ := by
  obtain ⟨γ, -, e, he, he1, m, hm⟩ := (X.h₃ true).le.2 i
  have heK : e ∈ K := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₃ he
  have hxK : ∀ l, X.C₃.x l ∈ K := fun l => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₃ (X.C₃.x_mem l).1
  have hfe : f = algebraMap k K γ * ⟨e, heK⟩ * ∏ l, (⟨X.C₃.x l, hxK l⟩ : K) ^ m l := Subtype.ext (by
    rw [hf, hm]; push_cast; rfl)
  have hQe : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨e, heK⟩‖ = 1 := by
    have h1 : ‖e‖ = 1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_eq_one_of_normValuation_eq_one he1
    have := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_restrictToBase_le_and_sub_lt Y hY ⟨e, heK⟩ he).2.2
    rw [← h1]; exact Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.norm_eq_of_norm_sub_lt (by rw [h1]; exact this)
  have hQx : ∀ l, ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨X.C₃.x l, hxK l⟩‖ = ‖X.C₃.x l‖ := fun l =>
    hY.2.1 l (IntermediateField.inclusion le_sup_left ⟨X.C₃.x l, hxK l⟩) rfl
  rw [hfe, map_mul, map_mul, map_prod, norm_mul, norm_mul, norm_prod, hQe, mul_one, AlgHom.commutes]
  simp only [map_zpow₀, norm_zpow, hQx]
  rw [show ((algebraMap k K γ * ⟨e, heK⟩ * ∏ l, (⟨X.C₃.x l, hxK l⟩ : K) ^ m l : K) : Ω) = algebraMap k Ω γ * e * ∏ l, X.C₃.x l ^ m l by push_cast; rfl]
  rw [norm_mul, norm_mul, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_eq_one_of_normValuation_eq_one he1, mul_one, norm_prod]
  simp only [norm_zpow]

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
