import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.OnZeroLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.ReductionMap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.LevelZeroChart.LevelZeroCharts
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.ChartValuation
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LiftExistenceDefs
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.CenterUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.ZeroSectionRestriction
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTauDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BallCenters
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.ValuationsOnZeroLocus
section

open NNReal
universe u

section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} {N : ℕ} {l : ℕ} {X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'}
  {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K'} {R : Subalgebra k K'}

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.valuations_on_zeroLocus (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ExistsWittLiftOfUntiltPoint.{u}) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ExistsTubePointOfChartLift k) (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ExistsUntiltMoveAtLevelZero k) (hnv : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupIsVariety k) (M : Submonoid ℤ)
    (hk : IsLocalization M k) [FaithfulSMul k K'] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra k (WittVector p O)] (hN1 : 1 ≤ N) (hpF : F₀.p = p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀ (some N))
    (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsEquivariantNormalCrossingsOpen p F₀ X' V Vp N)
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.LevelZeroChart p F₀ X' V R) (S₁ : Type u) [CommRing S₁] (G₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p D.baseLift N S₁) (g₀ : S₁)
    (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G₀ g₀ = 1) [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))]
    (T : K' →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)))
    (hψ : ∀ sB, T (algebraMap K K' ((D.baseChart.σ sB : D.baseChart.A) : K)) =
        algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ψ sB))))
    (hv : ∀ a, T (X'.v a) = algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.baseLift.v a)))))
    (u : Ideal (D.chart.S ⧸ Ideal.span {D.chart.C.equation p})) [u.IsPrime] (R' : Subalgebra k K') (hR' : R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.chart.A)
    (hcorr : ∀ s, ((D.chart.σ s : D.chart.A) : K') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R' ↔ Ideal.Quotient.mk _ s ∈ u)
    (W : ValuationSubring (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))))
    (hWd : IsDiscreteValuationRing W)
    (hW1 : ∀ x y : Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀), y ∉ u.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg) →
      algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))) x / algebraMap _ _ y ∈ W)
    (hW2 : ∀ x ∈ u.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg),
      W.valuation (algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))) x) < 1)
    (hZ : (1 : K') ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π R') :
    (∀ h ∈ R', T h ∈ W) ∧ ∀ i ∈ D.chart.C.xs, W.valuation (T ((D.chart.σ (D.chart.C.coord i) : D.chart.A) : K')) =
      W.valuation (algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
        (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.chart.C.coord i))))) := by
  classical
  have hinjE : Function.Injective (algebraMap (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
      (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)))) := IsFractionRing.injective _ _
  have : CharZero K' := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.charZero_of_isLocalization_int M hk
  have : CharZero (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))) :=
    (RingHom.charZero_iff T.injective).1 inferInstance
  obtain ⟨v, hv'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.exists_real_valuation_isEquiv W hWd
  let ℓ : S₁ →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) :=
    (algebraMap (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) _).comp
      ((algebraMap (S₁ ⧸ Ideal.span {G₀.FFn}) _).comp (Ideal.Quotient.mk (Ideal.span {G₀.FFn})))
  have hlt : ∀ z, v (ℓ z) < 1 ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G₀ z ∈ u := fun z =>
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.lt_one_iff_valuation_lt_one hv' (ℓ z)).trans ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.valuation_algebraMap_lt_one_iff_mem hinjE hW1 hW2
      (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) z))).trans (by rw [Ideal.mem_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk]))
  have hle : ∀ z, v (ℓ z) ≤ 1 := fun z => (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.le_one_iff_mem hv' _).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.algebraMap_mem_of_forall_div_mem hW1 _)
  have hp : v (p : FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))) < 1 := by
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.prime_mem_on_zeroLocus D u R' hR' hcorr hZ
    rw [map_natCast] at h1
    have h2 := (hlt (p : S₁)).2 (by rw [map_natCast]; exact h1)
    rwa [map_natCast] at h2
  obtain ⟨s, hs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.exists_finset_adjoin_eq_top_of_essFiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.essFiniteType_localizedQuotient G₀ g₀)
  obtain ⟨ξ, η, hξ, hη⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.exists_untilt_embedding_of_valuation p O Vp _ ⟨s, hs⟩ v hp hAC hF1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsPointOfSeminorm Vp) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp)
  have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp ξ hξ
  have : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) := hC.2.1
  obtain ⟨η₁, hη₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.exists_lift_of_injective_of_forall_mem_range (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ)) (IsFractionRing.injective _ _) (η.comp ℓ)
    (fun z => (hC.2.2.2.2.2.2 _).1 (by rw [RingHom.comp_apply, hη]; exact hle z))
  obtain ⟨τ, β, J, hJt, hJb, hJmk⟩ := hL p O Vp hAC D.chart.C D.baseChart.C D.baseLift N G₀ ξ hξ η₁
  have hnorm : ∀ z, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (J z) = v (ℓ z) := fun z => by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.untiltFieldNorm_mk Vp hξ, hJmk, hη₁, RingHom.comp_apply, hη]
  have hτ : ∀ i, Vp.v (τ i) = v (ℓ (G₀.ι₁ (D.chart.C.coord i))) := fun i => by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.untiltNorm_teichmuller Vp hξ, ← hJt, hnorm]
  have hβ : ∀ b, Vp.v (β b) < 1 := fun b => by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.untiltNorm_teichmuller Vp hξ, ← hJb, hnorm, hlt, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection_var]
    exact u.zero_mem
  have hFF : ℓ G₀.FFn = 0 := by
    simp only [ℓ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
  have hxα : ℓ (G₀.ι₁ (∏ i, D.chart.C.coord i ^ D.chart.C.α i)) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.monomial_ne_zero_of_charZero (C := D.chart.C) G₀ ℓ hFF
  have hprod : Vp.v (∏ i, τ i ^ D.chart.C.α i) = v (ℓ (G₀.ι₁ (∏ i, D.chart.C.coord i ^ D.chart.C.α i))) := by
    simp only [map_prod, map_pow, hτ]
  have hlift : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp D.chart.C (J.comp G₀.ι₁) τ := by
    refine ⟨fun i _ => ⟨1, isUnit_one, by rw [mul_one, RingHom.comp_apply, hJt]⟩, fun h0 => ?_, ?_⟩
    · have h1 : v (ℓ (G₀.ι₁ (∏ i, D.chart.C.coord i ^ D.chart.C.α i))) = 0 := by rw [← hprod, h0, map_zero]
      exact hxα ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.valuation_eq_zero_iff _).1 h1)
    · rw [hprod, hlt, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection_structureMap]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.monomial_mem_on_zeroLocus D u R' hR' hcorr hZ
  have hdist : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ((J.comp G₀.ι₁) (D.chart.C.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp D.chart.n D.chart.S D.chart.C _ τ hlift
  have hres : ∀ s, Vp.v (WittVector.constantCoeff ((J.comp G₀.ι₁) s)) < 1 ↔ Ideal.Quotient.mk _ s ∈ u := fun s => by
    rw [WittVector.constantCoeff_apply, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallCenters.untiltNorm_lt_one_iff hξ, RingHom.comp_apply, hnorm, hlt, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection_structureMap]
  obtain ⟨P, hPt, hPl, hPc⟩ := hP M hk K K' p F₀ N X' V O Vp hS D.chart u R' hR' hcorr _ τ hlift hdist hres
  have hJFF : J G₀.FFn ∈ Ideal.span {ξ} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hJmk]
    apply IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ)
    rw [hη₁, map_zero, RingHom.comp_apply, hFF, map_zero]
  obtain ⟨Q, -, hQv, hMove⟩ := hQ M hk K K' p F₀ N X' V O Vp hN1 hpF hB hAC hS R D S₁ G₀ ξ hξ J β τ hβ hJb hJFF hJt
    P hPt hPl (η.comp T)
    (fun sB => by rw [hJmk, hη₁]; simp only [RingHom.comp_apply]; rw [hψ sB]; rfl)
    (fun a => by rw [hJmk, hη₁]; simp only [RingHom.comp_apply]; rw [hv a]; rfl)
  obtain ⟨hSnc, -, hEq, Wm, hWm, hVW⟩ := hS
  obtain ⟨R'', hR''V, hsame, hmono⟩ := hEq.2 P hPt Q hMove
  have hWv : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety Wm := by
    obtain ⟨Jm, hJm, rfl⟩ := hWm
    exact (hnv K' l X'.F X'.F.X Jm X'.F.var X'.F.inv hJm.1 hJm.2.1).1
  have e : R'' = R' := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.center_unique (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) hWv P (hVW.1 hR''V) (hVW.1 (D.chart.sub hR')) hsame.1 hPc
  subst e
  have hQvT : ∀ h, Q.seminorm h = (v (T h) : ℝ) := fun h => by rw [hQv, RingHom.comp_apply, hη]
  refine ⟨fun h hh => ?_, fun i hi => ?_⟩
  · have h1 := (hsame.2.1.2 h hh).1
    rw [hQvT] at h1
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.le_one_iff_mem hv' _).1 (by exact_mod_cast h1)
  · have hne := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.coordinate_ne_zero D (hSnc R (D.chart.sub D.mem_spec)) i hi
    have hm := hmono _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.coordinate_mem_monomials D R'' hR' i hi hne)
    have hPv := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.pointValuation_of_lift D.chart (AlgHom.id k K') P _ τ hPl (D.chart.C.coord i) (τ i) (by rw [RingHom.comp_apply, hJt])
    rw [hQvT] at hm
    have h2 : (v (T ((D.chart.σ (D.chart.C.coord i) : D.chart.A) : K')) : ℝ) = (Vp.v (τ i) : ℝ) := hm.trans hPv
    rw [hτ i] at h2
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.valuation_eq_iff_of_isEquiv hv' _ _).1 (by exact_mod_cast h2)
end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.ValuationsOnZeroLocus
