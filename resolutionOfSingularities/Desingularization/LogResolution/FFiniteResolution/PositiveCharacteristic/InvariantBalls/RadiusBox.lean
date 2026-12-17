import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.IdealNormContinuity
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem idealNorm_boundaryIdeal_pos (hL : BallAppending.CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {η : A.Point} (hη : η ∈ A.F.tube A.space) : 0 < A.idealNorm A.F.π η := by
  obtain ⟨hmod, hq⟩ := hL.model.self A.F
  have hop : IsOpenIn A.F.X A.F.X := ⟨subset_rfl, fun R hR => hL.var.pt A.F.var hR⟩
  exact hL.model.pos hmod hop hq.1 hq.2.2 hη

def radiusBox {A : LocalizedFrame k} {ι : Type} (η : A.Point) (N : ι → ℕ) : Set (ι → ℝ) :=
  {c | ∀ a, A.idealNorm A.F.π η ^ N a ≤ c a ∧ c a ≤ 1}

theorem isClosed_radiusBox {A : LocalizedFrame k} {ι : Type} (η : A.Point) (N : ι → ℕ) : IsClosed (radiusBox η N) := by
  have e : radiusBox η N = ⋂ a, ({c : ι → ℝ | A.idealNorm A.F.π η ^ N a ≤ c a} ∩ {c | c a ≤ 1}) := by
    ext c
    simp only [radiusBox, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff]
  rw [e]
  exact isClosed_iInter fun a => (isClosed_le continuous_const (continuous_apply a)).inter
    (isClosed_le (continuous_apply a) continuous_const)

theorem pos_of_mem_radiusBox (hL : BallAppending.CommutativeAlgebraHypotheses k) {A : LocalizedFrame k} {ι : Type} {η : A.Point} (hη : η ∈ A.F.tube A.space) (N : ι → ℕ) :
    ∀ c ∈ radiusBox η N, ∀ a, 0 < c a :=
  fun c hc a => lt_of_lt_of_le (pow_pos (idealNorm_boundaryIdeal_pos hL A hη) _) (hc a).1

theorem continuousOn_idealNorm_radiusBox (hL : BallAppending.CommutativeAlgebraHypotheses k) (hGC : GaussPointsOfCubes k) (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι]
    (v : ι → B.K) (N : ι → ℕ) (hcube : IsCube A B i v N) (η : A.Point) (hη : η ∈ A.F.tube A.space) (ζ : (ι → ℝ) → B.Point)
    (hG : ∀ c ∈ radiusBox η N, IsGaussExtension i v c η (ζ c)) (J : IdealSheaf k B.K) (hJ : IsCoherentIdeal B.space J) :
    ContinuousOn (fun c => B.idealNorm J (ζ c)) (radiusBox η N) := by
  refine continuousOn_idealNorm hL.base hL.valuation_point B.F.var hJ (isClosed_radiusBox η N) (pos_of_mem_radiusBox hL hη N) hG fun c hc => ?_
  exact ((hGC A B i ι v N hcube).2 η (ζ c) c hη hc (hG c hc)).1.2.2

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
