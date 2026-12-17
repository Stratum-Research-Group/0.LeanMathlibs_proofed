import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.OpenMoveTubePredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ValuationLtOneIdeal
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

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GaussNormEqSupOpenMoves end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GaussNormEqSupOpenMoves
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ValuationLtOneIdeal end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ValuationLtOneIdeal

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

namespace TubePointExistence

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ValuationLtOneIdeal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ValuationLtOneIdeal
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] [CharP kb p] {red : Λ →+* kb} {nt : ℕ} {t : Fin nt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l} {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV} {ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t}
  {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV} {r₀ : ℕ} {KY : Type u} [Field KY] [Algebra kb KY]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TubePointExistence.tiltEmbedding_prod_pow_eq_uniformizer (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) :
    Y.ib (∏ k, TD.tiltCoord k ^ TD.α k) = (Y.πA a : KY) := by
  rw [(Y.hπA a).2, map_prod]
  push_cast
  simp only [map_pow, Y.hXA]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TubePointExistence.exists_tubePoint_of_integral_of_uniformizer_lt_one (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb KY)
    (hs : ζ.R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (Y.A a)) (hval : ∀ x : Y.A a, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ x c) (c : O)
    (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (Y.πA a : KY) c) (hc0 : c ≠ 0) (hc1 : Vp.v c < 1) : ∃ ζ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TubePoint Y, ζ'.1 = ζ := by
  classical
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation Vp
  set A := Y.A a with hAdef
  have hA : A ≤ ζ.R := fun x hx => (hval ⟨x, hx⟩).elim fun _ h => h.1
  have hO : ∀ x : A, ∃ c : O, ζ.η ⟨x, hA x.2⟩ = algebraMap O (FractionRing O) c :=
    fun x => (hval x).elim fun c h => ⟨c, h.2⟩
  let e := integralResidueMap Vp A ζ hA hO
  have hespec : ∀ x : A, algebraMap O (FractionRing O) (e x) = ζ.η ⟨x, hA x.2⟩ := algebraMap_integralResidueMap Vp A ζ hA hO
  obtain ⟨w0, hw0⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_liesOver_of_seminorm_le_one Vp ζ fun c => by
    show ζ.seminorm ((algebraMap kb A c : A) : KY) ≤ 1
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm
    rw [dif_pos (hA (algebraMap kb A c).2), ← hespec, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.norm_algebraMap]
    exact_mod_cast Vp.le_one _
  let w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb KY :=
    ⟨w0.R, w0.v, w0.junk, w0.nonneg, w0.one, w0.mul, w0.add, w0.triv, w0.supp⟩
  have hwR : w.R = ζ.R := hw0.1
  have hwv : ∀ f, w.v f = ζ.seminorm f := hw0.2
  have hmem : ∀ x ∈ ζ.R, x ∈ w.R := fun x hx => by rw [hwR]; exact hx
  have hwA : ∀ x : A, w.v x = (Vp.v (e x) : ℝ) := by
    intro x
    rw [hwv]; unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm
    rw [dif_pos (hA x.2), ← hespec, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.norm_algebraMap]
  have hXeq : Y.FY.X = ⋃ a, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (Y.A a) := Y.FY_X
  have hζX : ζ.R ∈ Y.FY.X := by rw [hXeq]; exact Set.mem_iUnion.2 ⟨a, hs⟩
  have hwX : w.R ∈ Y.FY.X := by rw [hwR]; exact hζX
  have hunit : ∀ b : A, e b ≠ 0 → (b : KY)⁻¹ ∈ ζ.R ∧ (b : KY) ≠ 0 := by
    intro b hb
    have h0 : ζ.η ⟨b, hA b.2⟩ ≠ 0 := by
      rw [← hespec]; exact fun h => hb (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.inj (by rw [h, map_zero]))
    have hU : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn ζ.R (b : KY) := by
      by_contra hn; exact h0 ((ζ.ker ⟨b, hA b.2⟩).2 hn)
    exact ⟨hU.2.2, hU.2.1⟩
  have heπ : e (Y.πA a) = c := by
    obtain ⟨h, hη⟩ := hc
    apply Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.inj
    rw [hespec]; exact hη
  obtain ⟨hπinv, hπne⟩ := hunit (Y.πA a) (by rw [heπ]; exact hc0)
  have hw1 : (1 : KY) ∈ Y.FY.π w.R := by
    rw [hwR, Y.FY_π _ hζX, tiltEmbedding_prod_pow_eq_uniformizer Y a]
    show (1 : KY) ∈ Submodule.span ζ.R {(Y.πA a : KY)}
    refine Submodule.mem_span_singleton.2 ⟨⟨_, hπinv⟩, ?_⟩
    show (Y.πA a : KY)⁻¹ * (Y.πA a : KY) = 1
    exact inv_mul_cancel₀ hπne
  have := valuationLtOneIdeal_isPrime Vp
  let P₀ : Ideal A := (valuationLtOneIdeal Vp).comap e
  have hP₀ : P₀.IsPrime := Ideal.comap_isPrime e (valuationLtOneIdeal Vp)
  let R₀ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P₀
  have hR₀X : R₀ ∈ Y.FY.X := by rw [hXeq]; exact Set.mem_iUnion.2 ⟨a, ⟨P₀, hP₀, rfl⟩⟩
  have hR₀le : R₀ ≤ ζ.R := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hA hx) ?_)
    rintro x ⟨b, hb, rfl⟩
    refine (hunit b fun h => hb ?_).1
    show Vp.v (e b) < 1
    rw [h, map_zero]; exact zero_lt_one
  have hAR : ∀ x : A, (x : KY) ∈ ζ.R := fun x => hA x.2
  have hvf : ∀ f ∈ R₀, ∃ a b : A, b ∉ P₀ ∧ f = a / b ∧ w.v f = (Vp.v (e a) : ℝ) := by
    intro f hf
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt hP₀).1 hf
    refine ⟨a, b, hb, rfl, ?_⟩
    have hb1 : Vp.v (e b) = 1 := (lt_or_eq_of_le (Vp.le_one _)).resolve_left hb
    have hm := w.mul _ (hmem _ (hR₀le hf)) _ (hmem _ (hAR b))
    rw [div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb), hwA, hwA, hb1, NNReal.coe_one, mul_one] at hm
    exact hm.symm
  have hle1 : ∀ f ∈ R₀, w.v f ≤ 1 := by
    intro f hf; obtain ⟨a, -, -, -, h⟩ := hvf f hf; rw [h]; exact_mod_cast Vp.le_one _
  have hcent : w.HasCenterOn R₀ := by
    refine ⟨fun x hx => hmem _ (hR₀le hx), fun f hf => ⟨hle1 f hf, ⟨fun hlt hU => ?_, fun hn => ?_⟩⟩⟩
    · obtain ⟨-, hne, hinv⟩ := hU
      have hm := w.mul _ (hmem _ (hR₀le hf)) _ (hmem _ (hR₀le hinv))
      rw [mul_inv_cancel₀ hne, w.one] at hm
      have := mul_le_mul_of_nonneg_left (hle1 _ hinv) (w.nonneg f)
      rw [← hm, mul_one] at this
      linarith
    · by_contra hge
      obtain ⟨a, b, hb, rfl, h⟩ := hvf f hf
      rw [h] at hge
      have ha : a ∉ P₀ := fun ha => hge (by exact_mod_cast (show Vp.v (e a) < 1 from ha))
      apply hn
      refine ⟨hf, div_ne_zero (coe_ne_zero_of_not_mem ha) (coe_ne_zero_of_not_mem hb), ?_⟩
      rw [inv_div]; exact (mem_localizationAt hP₀).2 ⟨b, a, ha, rfl⟩
  have hπw : w.v (Y.πA a : KY) < 1 := by
    rw [hwA, heπ]; exact_mod_cast hc1
  have hpull : (1 : KY) ∉ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback Y.FY.X Y.FY.π R₀ := by
    intro h1
    have hsub : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback Y.FY.X Y.FY.π R₀ ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R₀ {(Y.πA a : KY)} := by
      refine Submodule.span_le.2 ?_
      rintro f ⟨R, hRX, hdom, hf⟩
      have hf' : f ∈ Submodule.span R {(Y.πA a : KY)} := by
        have := Y.FY_π R hRX
        rw [tiltEmbedding_prod_pow_eq_uniformizer Y a] at this
        rw [this] at hf; exact hf
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hf'
      exact Submodule.mem_span_singleton.2 ⟨⟨r, hdom.1 r.2⟩, hr⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hsub h1)
    have hr' : (r : KY) * (Y.πA a : KY) = 1 := hr
    have hm := w.mul _ (hmem _ (hR₀le r.2)) _ (hmem _ (hAR (Y.πA a)))
    rw [hr', w.one] at hm
    have := mul_le_mul_of_nonneg_right (hle1 _ r.2) (w.nonneg (Y.πA a : KY))
    rw [← hm, one_mul] at this
    linarith
  exact ⟨⟨ζ, w, ⟨hwX, hw1, R₀, ⟨hR₀X, hpull⟩, hcent⟩, hw0⟩, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TubePointExistence.exists_tubePoint_of_uniformizer_eq (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) (E : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ProductExtension (Y.L a).doubleChart KY) (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb KY)
    (hAEq : E.A = Y.A a) (hπ : (E.πA : KY) = (Y.πA a : KY)) (hZ : E.IsIntegralCentredPoint ζ) : ∃ ζ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TubePoint Y, ζ'.1 = ζ := by
  obtain ⟨hs, hval, c, hc, hc0, hc1⟩ := hZ
  have hs' : ζ.R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (Y.A a) := by rw [← hAEq]; exact hs
  have hc' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (Y.πA a : KY) c := by rw [← hπ]; exact hc
  exact exists_tubePoint_of_integral_of_uniformizer_lt_one Y a ζ hs' (fun x => hval ⟨x, by rw [hAEq]; exact x.2⟩) c hc' hc0 hc1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TubePointExistence.exists_tubePoint_of_tiltFieldEmbedding_eq (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) (E : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ProductExtension (Y.L a).doubleChart KY) (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb KY)
    (hAEq : E.A = Y.A a) (hib : E.ib = Y.ib) (hZ : E.IsIntegralCentredPoint ζ) : ∃ ζ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TubePoint Y, ζ'.1 = ζ :=
  exists_tubePoint_of_uniformizer_eq Y a E ζ hAEq (by rw [E.hπA, (Y.hπA a).1, hib]) hZ

end TubePointExistence
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
