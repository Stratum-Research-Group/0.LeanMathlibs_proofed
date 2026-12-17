import Desingularization.LogResolution.StableChartRefinement.PushforwardHypotheses
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
import Desingularization.LogResolution.StableChartRefinement.TorusInvariantField
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization
variable {k κ : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime]
  [CharP k p] {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}
variable {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTower p (adjoinTuple K₀ T) a FF ℓA}

theorem StandingHypotheses.isFull_and_hasLocalMonomialization {Y : PushedValuation X} (H : StandingHypotheses K₀ T a FF ℓA X Y) : IsFull (normValuation _) K₀ ∧ HasLocalMonomialization κg (normValuation _) (adjoinTuple K₀ T) := by
  obtain ⟨hBig, hCS⟩ := AdditiveWords.hahnFieldIsLargeComplete k κ p H.inf
  have := hCS
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ∀ c : k, c ≠ 0 → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 := fun c hc =>
    NNReal.eq (norm_algebraMap_eq_one_of_ne_zero c hc)
  obtain ⟨hG, hE⟩ := torusInvariant_isGaussExtension hw κg K₀ j T N a H.ess H.ai H.ga fun i => (H.tor i).elim fun t ht => ⟨FF t, ht⟩
  have hF : IsFull (normValuation _) K₀ :=
    (isFull_iff_isFull_adjoinTuple H.ess.1 (fun i => nnnorm_pos.2 (H.ai.ne_zero i)) hG).2 H.full
  refine ⟨hF, hE ?_⟩
  have h := H.elu K₀.val (by rw [IntermediateField.fieldRange_val]; exact hF)
  rw [show Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.movedGround κg K₀.val = κg from movedGround_val H.ess.mem_of_mem_ground] at h
  rwa [IntermediateField.fieldRange_val] at h

theorem StandingHypotheses.hasLocalMonomialization_adjoinTuple {Y : PushedValuation X} (H : StandingHypotheses K₀ T a FF ℓA X Y) : HasLocalMonomialization κg (normValuation _) (adjoinTuple K₀ T) := H.isFull_and_hasLocalMonomialization.2

end Desingularization.LogResolution.PushedBall.PushedFamilies
