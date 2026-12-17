import Desingularization.SemistableReduction.PolydiscInvariance.CubeDecompositionDefs
import Desingularization.SemistableReduction.SeriesFamilies.BallPresentations
import Desingularization.SemistableReduction.LocalDominatingModels.NormCalculus
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CellDecompositionExists
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

theorem spansFractionField_of_mem_isNormalVariety {K : Type u} [Field K] [Algebra k K] (hV : BirationalAlgebra.NormalVarietyProperties k) (hB : BirationalAlgebra.SubalgebraSpectrumProperties k)
    {W : Desingularization.LogRegularModels.Model k K} {R : Subalgebra k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hR : R ∈ W) : SpansFractionField R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  have hloc := (hB.spec_iff.1 hRA).2
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
  exact ⟨a, hloc.1 ha, b, hloc.1 hb, hb0, rfl⟩

section
variable {A₀ Ac : LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point}

theorem isPureTranscendentalExtension_of_isCube {N : ι → ℕ} (h : IsCube A₀ Ac ic μ N) : IsPureTranscendentalExtension ic μ := ⟨h.indep, h.gen⟩

theorem exists_isGaussExtension_unique (hG : GaussExtensionProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) {N : ι → ℕ} (hc : IsCube A₀ Ac ic μ N)
    (hη : η ∈ A₀.F.tube A₀.space) :
    ∃ ζ : (ι → ℝ) → Ac.Point, ∀ c : ι → ℝ, (∀ a, 0 < c a) → IsGaussExtension ic μ c η (ζ c) ∧
      ∀ ζ', IsGaussExtension ic μ c η ζ' → ζ' = ζ c := by
  have hfr : SpansFractionField η.R := spansFractionField_of_mem_isNormalVariety hV hB A₀.F.var hη.1
  have ex := fun (c : ι → ℝ) (h : ∀ a, 0 < c a) => hG.ex ic μ c η (isPureTranscendentalExtension_of_isCube hc) hfr h
  classical
  refine ⟨fun c => if h : ∀ a, 0 < c a then (ex c h).exists.choose
    else (ex (fun _ => 1) (fun _ => one_pos)).exists.choose, fun c hpos => ?_⟩
  simp only [dif_pos hpos]
  exact ⟨(ex c hpos).exists.choose_spec,
    fun ζ' h' => (ex c hpos).unique h' (ex c hpos).exists.choose_spec⟩

end
end Desingularization.SemistableReduction.CubeTranslations.CellDecompositionExists
