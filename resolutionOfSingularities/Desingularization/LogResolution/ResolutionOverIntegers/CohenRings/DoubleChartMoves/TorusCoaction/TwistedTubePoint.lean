import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ValuationLtOneIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.CharacterTwistPredicates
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

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ValuationLtOneIdeal

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.existsTwistedTubePoint {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
    (Λ kb : Type u) [CommRing Λ] [Field kb] : ExistsTubePointOfRingHom Vp Λ kb := by
  intro red nt t K₀ KV _ _ _ _ _ _ l FV TD ek F₀ N X' V r₀ KY _ _ Y a φ hT0 hT1
  classical
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation Vp
  obtain ⟨ζ', hR, hη⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ValuationLtOneIdeal.exists_tiltPoint_of_ringHom Vp (Y.A a) φ
  have hAR : Y.A a ≤ ζ'.R := fun x hx => hR ▸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.le_localizationAt _ _ hx
  have hv : ∀ x : Y.A a, ζ'.seminorm x = (Vp.v (φ x) : ℝ) := by
    intro x
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm
    rw [dif_pos (hAR x.2), hη x (hAR x.2), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.norm_algebraMap]
  obtain ⟨w0, hw0⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_liesOver_of_seminorm_le_one Vp ζ' fun c => by
    have h := hv (algebraMap kb (Y.A a) c)
    rw [show ((algebraMap kb (Y.A a) c : Y.A a) : KY) = algebraMap kb KY c from rfl] at h
    rw [h]; exact_mod_cast Vp.le_one _
  let w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb KY :=
    ⟨w0.R, w0.v, w0.junk, w0.nonneg, w0.one, w0.mul, w0.add, w0.triv, w0.supp⟩
  have hwR : w.R = ζ'.R := hw0.1
  have hwv : ∀ f, w.v f = ζ'.seminorm f := hw0.2
  have hwA : ∀ x : Y.A a, w.v x = (Vp.v (φ x) : ℝ) := fun x => (hwv _).trans (hv x)
  have hmem : ∀ x ∈ ζ'.R, x ∈ w.R := fun x hx => by rw [hwR]; exact hx
  have hπ : Y.ib (∏ k, TD.tiltCoord k ^ TD.α k) = (Y.πA a : KY) := by
    rw [(Y.hπA a).2, map_prod]
    push_cast
    simp only [map_pow, Y.hXA]
  have hπne : (Y.πA a : KY) ≠ 0 := fun h => hT0 (by rw [show Y.πA a = 0 from Subtype.ext h, map_zero])
  have hP : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hRs : ζ'.R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (Y.A a) := ⟨RingHom.ker φ, hP, hR⟩
  have hζX : ζ'.R ∈ Y.FY.X := by rw [Y.FY_X]; exact Set.mem_iUnion.2 ⟨a, hRs⟩
  have hwX : w.R ∈ Y.FY.X := by rw [hwR]; exact hζX
  have hπinv : (Y.πA a : KY)⁻¹ ∈ ζ'.R := by
    rw [hR]
    exact Algebra.subset_adjoin (Or.inr ⟨Y.πA a, fun h => hT0 (RingHom.mem_ker.1 h), rfl⟩)
  have hw1 : (1 : KY) ∈ Y.FY.π w.R := by
    rw [hwR, Y.FY_π _ hζX, hπ]
    show (1 : KY) ∈ Submodule.span ζ'.R {(Y.πA a : KY)}
    exact Submodule.mem_span_singleton.2 ⟨⟨_, hπinv⟩, by show (Y.πA a : KY)⁻¹ * (Y.πA a : KY) = 1; exact inv_mul_cancel₀ hπne⟩
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ValuationLtOneIdeal.valuationLtOneIdeal_isPrime Vp
  let P₀ : Ideal (Y.A a) := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ValuationLtOneIdeal.valuationLtOneIdeal Vp).comap φ
  have hP₀ : P₀.IsPrime := Ideal.comap_isPrime φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ValuationLtOneIdeal.valuationLtOneIdeal Vp)
  let R₀ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (Y.A a) P₀
  have hR₀X : R₀ ∈ Y.FY.X := by rw [Y.FY_X]; exact Set.mem_iUnion.2 ⟨a, ⟨P₀, hP₀, rfl⟩⟩
  have hR₀le : R₀ ≤ ζ'.R := by
    rw [hR]
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.le_localizationAt _ _ hx) ?_)
    rintro x ⟨b, hb, rfl⟩
    refine Algebra.subset_adjoin (Or.inr ⟨b, fun h => hb ?_, rfl⟩)
    show Vp.v (φ b) < 1
    rw [RingHom.mem_ker.1 h, map_zero]; exact zero_lt_one
  have hvf : ∀ f ∈ R₀, ∃ a' b : Y.A a, b ∉ P₀ ∧ f = a' / b ∧ w.v f = (Vp.v (φ a') : ℝ) := by
    intro f hf
    obtain ⟨a', b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.mem_localizationAt hP₀).1 hf
    refine ⟨a', b, hb, rfl, ?_⟩
    have hb1 : Vp.v (φ b) = 1 := (lt_or_eq_of_le (Vp.le_one _)).resolve_left hb
    have hm := w.mul _ (hmem _ (hR₀le hf)) _ (hmem _ (hAR b.2))
    rw [div_mul_cancel₀ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.coe_ne_zero_of_not_mem hb), hwA, hwA, hb1, NNReal.coe_one, mul_one] at hm
    exact hm.symm
  have hle1 : ∀ f ∈ R₀, w.v f ≤ 1 := by
    intro f hf; obtain ⟨a', -, -, -, h⟩ := hvf f hf; rw [h]; exact_mod_cast Vp.le_one _
  have hcent : w.HasCenterOn R₀ := by
    refine ⟨fun x hx => hmem _ (hR₀le hx), fun f hf => ⟨hle1 f hf, ⟨fun hlt hU => ?_, fun hn => ?_⟩⟩⟩
    · obtain ⟨-, hne, hinv⟩ := hU
      have hm := w.mul _ (hmem _ (hR₀le hf)) _ (hmem _ (hR₀le hinv))
      rw [mul_inv_cancel₀ hne, w.one] at hm
      have := mul_le_mul_of_nonneg_left (hle1 _ hinv) (w.nonneg f)
      rw [← hm, mul_one] at this
      linarith
    · by_contra hge
      obtain ⟨a', b, hb, rfl, h⟩ := hvf f hf
      rw [h] at hge
      have ha : a' ∉ P₀ := fun ha => hge (by exact_mod_cast (show Vp.v (φ a') < 1 from ha))
      apply hn
      refine ⟨hf, div_ne_zero (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.coe_ne_zero_of_not_mem ha) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.coe_ne_zero_of_not_mem hb), ?_⟩
      rw [inv_div]; exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.mem_localizationAt hP₀).2 ⟨b, a', ha, rfl⟩
  have hpull : (1 : KY) ∉ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback Y.FY.X Y.FY.π R₀ := by
    intro h1
    have hsub : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback Y.FY.X Y.FY.π R₀ ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R₀ {(Y.πA a : KY)} := by
      refine Submodule.span_le.2 ?_
      rintro f ⟨R, hRX, hdom, hf⟩
      rw [Y.FY_π R hRX, hπ] at hf
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hf
      exact Submodule.mem_span_singleton.2 ⟨⟨r, hdom.1 r.2⟩, hr⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hsub h1)
    have hr' : (r : KY) * (Y.πA a : KY) = 1 := hr
    have hTw : w.v (Y.πA a : KY) < 1 := by rw [hwA]; exact_mod_cast hT1
    have hm := w.mul _ (hmem _ (hR₀le r.2)) _ (hmem _ (hAR (Y.πA a).2))
    rw [hr', w.one] at hm
    have := mul_le_mul_of_nonneg_right (hle1 _ r.2) (w.nonneg (Y.πA a : KY))
    rw [← hm, one_mul] at this
    linarith
  exact ⟨⟨ζ', w, ⟨hwX, hw1, R₀, ⟨hR₀X, hpull⟩, hcent⟩, hw0⟩, fun f => ⟨hAR f.2, hη f (hAR f.2)⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
