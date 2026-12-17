import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalHypothesesAndConclusions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.OrderCalculus
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTaylorProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCellDecomposition
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem isFractionSubalgebra_of_mem {K : Type u} [Field K] [Algebra k K] (hV : BirationalSubalgebras.VarietyProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k)
    {W : BirationalSpace k K} {R : Subalgebra k K} (hW : IsNormalSeparatedVariety W) (hR : R ∈ W) : IsFractionSubalgebra R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  have hloc := (hB.spec_iff.1 hRA).2
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
  exact ⟨a, hloc.1 ha, b, hloc.1 hb, hb0, rfl⟩

section
variable {A₀ Ac : LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point}

theorem isPureTranscendentalBy_of_isCube {N : ι → ℕ} (h : IsCube A₀ Ac ic μ N) : IsPureTranscendentalBy ic μ := ⟨h.indep, h.gen⟩

theorem exists_unique_isGaussExtension (hG : GaussExtensionProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) {N : ι → ℕ} (hc : IsCube A₀ Ac ic μ N)
    (hη : η ∈ A₀.F.tube A₀.space) :
    ∃ ζ : (ι → ℝ) → Ac.Point, ∀ c : ι → ℝ, (∀ a, 0 < c a) → IsGaussExtension ic μ c η (ζ c) ∧
      ∀ ζ', IsGaussExtension ic μ c η ζ' → ζ' = ζ c := by
  have hfr : IsFractionSubalgebra η.R := isFractionSubalgebra_of_mem hV hB A₀.F.var hη.1
  have ex := fun (c : ι → ℝ) (h : ∀ a, 0 < c a) => hG.ex ic μ c η (isPureTranscendentalBy_of_isCube hc) hfr h
  classical
  refine ⟨fun c => if h : ∀ a, 0 < c a then (ex c h).exists.choose
    else (ex (fun _ => 1) (fun _ => one_pos)).exists.choose, fun c hc => ?_⟩
  simp only [dif_pos hc]
  exact ⟨(ex c hc).exists.choose_spec, fun ζ' h' => (ex c hc).unique h' (ex c hc).exists.choose_spec⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCellDecomposition
