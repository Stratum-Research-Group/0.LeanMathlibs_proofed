import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.CharacterTwistPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace ChartUniformizerGrading

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ChartUniformizerGrading.pow_mem_component {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading k K j)
    {w : Fin j → ℤ} {x : K} (hx : x ∈ G.pc w) (n : ℕ) : x ^ n ∈ G.pc (n • w) := by
  induction n with
  | zero => simpa using G.one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact G.mul _ _ _ _ ih hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ChartUniformizerGrading.prod_mem_component {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading k K j)
    {ι : Type*} (s : Finset ι) (f : ι → K) (w : ι → Fin j → ℤ) (h : ∀ i, f i ∈ G.pc (w i)) :
    ∏ i ∈ s, f i ∈ G.pc (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.one
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi]; exact G.mul _ _ _ _ (h i) ih

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {nt : ℕ} {t : Fin nt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
  [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV} {ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV} {r₀ : ℕ} {KY : Type u} [Field KY] [Algebra kb KY]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ChartUniformizerGrading.chartUniformizer_eq_tiltEmbedding_prod (Y : LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) :
    (Y.πA a : KY) = Y.ib (∏ k, TD.tiltCoord k ^ TD.α k) := by
  rw [(Y.hπA a).2, map_prod]
  simp only [SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, Y.hXA, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ChartUniformizerGrading.chartUniformizer_mem_component (Y : LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) :
    (Y.πA a : KY) ∈ Y.FY.G.pc (∑ k, TD.α k • torusWeight l TD.r k) := by
  rw [chartUniformizer_eq_tiltEmbedding_prod, map_prod]
  refine prod_mem_component _ _ _ _ (fun k => ?_)
  rw [map_pow]
  exact pow_mem_component _ (Y.FY_G _ _ (TD.clauses.2.2.2.2.2.2.2.2.2.2.1 k).2) _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ChartUniformizerGrading.chartUniformizer_value_ne_zero_and_lt_one (Y : LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) (ζ : TubePoint Y) (c : O)
    (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 (Y.πA a : KY) c) : c ≠ 0 ∧ Vp.v c < 1 := by
  obtain ⟨hmem, hη⟩ := hc
  have hx := chartUniformizer_eq_tiltEmbedding_prod Y a
  obtain ⟨w, hw, hRw, hv⟩ := ζ.2
  simp only [Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusVarietyWithBoundary.tube, Set.mem_ofPred_eq] at hw
  obtain ⟨hwX, hw1, R, ⟨hRX, hR1⟩, hcen⟩ := hw
  constructor
  · rw [Y.FY_π _ hwX, ← hx] at hw1
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hw1
    have hr' : (r : KY) * (Y.πA a : KY) = 1 := hr
    have hne : (Y.πA a : KY) ≠ 0 := fun h0 => by rw [h0, mul_zero] at hr'; exact zero_ne_one hr'
    have hinv : (Y.πA a : KY)⁻¹ ∈ ζ.1.R := by
      rw [← hRw, inv_eq_of_mul_eq_one_left hr']; exact r.2
    intro hc0
    rw [hc0, map_zero] at hη
    exact ((ζ.1.ker _).1 hη) ⟨hmem, hne, hinv⟩
  · rw [Y.FY_X, Set.mem_iUnion] at hRX
    obtain ⟨a', P, hP, hRP⟩ := hRX
    have hAR : Y.A a' ≤ R := by
      rw [hRP]; intro y hy; exact Algebra.subset_adjoin (Or.inl hy)
    have hπR : (Y.πA a : KY) ∈ R := by rw [hx, ← chartUniformizer_eq_tiltEmbedding_prod Y a']; exact hAR (Y.πA a').2
    have hnU : ¬ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R (Y.πA a : KY) := by
      intro hU
      apply hR1
      refine Submodule.subset_span ⟨R, ?_, ⟨le_rfl, subset_rfl⟩, ?_⟩
      · rw [Y.FY_X, Set.mem_iUnion]; exact ⟨a', P, hP, hRP⟩
      · rw [Y.FY_π _ (by rw [Y.FY_X, Set.mem_iUnion]; exact ⟨a', P, hP, hRP⟩), ← hx]
        refine Submodule.mem_span_singleton.2 ⟨⟨_, hU.2.2⟩, ?_⟩
        exact inv_mul_cancel₀ hU.2.1
    have hlt : w.v (Y.πA a : KY) < 1 := ((hcen.2 _ hπR).2).2 hnU
    rw [hv] at hlt
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm at hlt
    rw [dif_pos hmem, hη, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.norm_algebraMap] at hlt
    exact_mod_cast hlt
end

end ChartUniformizerGrading

section
variable (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb]
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.chartUniformizerIsHomogeneous : ChartUniformizerIsHomogeneous Vp Λ kb := by
  intro red nt t K₀ KV _ _ _ _ _ _ l FV TD ek F₀ N X' V r₀ KY _ _ Y a
  exact ⟨_, ChartUniformizerGrading.chartUniformizer_mem_component Y a⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.chartUniformizerHasSmallValue : TubePointUniformizerValueInOpenUnitBall Vp Λ kb := by
  intro red nt t K₀ KV _ _ _ _ _ _ l FV TD ek F₀ N X' V r₀ KY _ _ Y a ζ c hc
  exact ChartUniformizerGrading.chartUniformizer_value_ne_zero_and_lt_one Y a ζ c hc
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
