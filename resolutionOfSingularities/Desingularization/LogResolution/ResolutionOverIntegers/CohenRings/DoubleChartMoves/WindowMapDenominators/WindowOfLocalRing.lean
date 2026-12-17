import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.RigidityOfDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.EvalToFieldQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedChartsAtPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal

universe u

namespace DistinguishedPowerSeries

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.DistinguishedPowerSeries.map_distinguishedPowerSeries {n : ℕ} (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (π₀ : O)
    (h : MvPowerSeries (Fin n) (WittVector p O)) :
    ψ (distinguishedPowerSeries π₀ h) = (p : WittVector p O) - WittVector.teichmuller p π₀ * ψ h := by
  unfold distinguishedPowerSeries
  rw [map_sub, map_mul, AlgHom.commutes, AlgHom.commutes]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.DistinguishedPowerSeries.exists_isBallPt_sub_map_mem_span_of_isSimilar {mt : ℕ} {t : Fin mt → k} {F₀ : InvertibleBoundaryVariety k K 0 p t} {N l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace k K'} {R : Subalgebra k K'}
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) (Vp : PerfectCompleteValuation p O) (j₁ : D.c.S →+* WittVector p O) (τ₁ : Fin D.c.n → O)
    (W : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.WindowData D Vp N j₁ τ₁)
    (κ : D.c.S →+* MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) ⧸
      Ideal.span {distinguishedPowerSeries (∏ i, W.τB i ^ D.cB.C.α i) W.h})
    (hκFF : κ (D.c.C.definingEquation p) = 0)
    (hκs : ∀ (y : D.c.A) (s : D.c.S), Ideal.Quotient.mk _ s = D.c.fch.ι y →
      ∀ (a : MvPolynomial (Fin l) D.cB.A) (d : ℕ), (y : K') * evalToField D W.s0 ^ d = evalToField D a →
        κ s * evalToPowerSeriesQuotient D.cB.C D.cB.fch.ι W.ιB (∏ i, W.τB i ^ D.cB.C.α i) W.h W.map_equation_eq_distinguishedPowerSeries (fun a => j₁ (D.B.v a)) W.s0 ^ d =
          evalToPowerSeriesQuotient D.cB.C D.cB.fch.ι W.ιB (∏ i, W.τB i ^ D.cB.C.α i) W.h W.map_equation_eq_distinguishedPowerSeries (fun a => j₁ (D.B.v a)) a)
    (hRd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.BaseLiftReadAtBallPoint Vp D.cB.n l D.cB.S) (hAC : MonicPolynomialsHaveRoots Vp) (hN : 1 ≤ N)
    (j₂ : D.c.S →+* WittVector p O) (τ₂ : Fin D.c.n → O) (hL₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp D.c.C j₂ τ₂)
    (hD₂ : IsDistinguished Vp (j₂ (D.c.C.definingEquation p)))
    (hSim : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsSimilar Vp D.cB.C N (j₁.comp D.B.L.Φ) (j₂.comp D.B.L.Φ) (fun a => j₁ (D.B.v a)) (fun a => j₂ (D.B.v a))
      (Vp.v (∏ i, τ₁ i ^ D.c.C.α i))) :
    ∃ (ε : Fin (D.cB.n + l) → O)
      (ψ : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      IsOpenUnitBallPoint Vp ε ψ ∧ Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius Vp ε ≤ Vp.v (∏ i, τ₁ i ^ D.c.C.α i) ∧
      ∀ s (g : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)),
        Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries (∏ i, W.τB i ^ D.cB.C.α i) W.h}) g = κ s →
        j₂ s - ψ g ∈ Ideal.span {j₂ (D.c.C.definingEquation p)} := by
  obtain ⟨J', hJ'⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) D.c.n D.c.S D.c.C j₂).1
  obtain ⟨J, hJ⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) D.cB.n D.cB.S D.cB.C (j₂.comp D.B.L.Φ)).1
  obtain ⟨⟨τB₂, hLB₂, -⟩, -⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.logLiftFormalExpansionFunctorial Vp D.cB.n D.c.n D.cB.S D.c.S D.cB.C D.c.C D.B.L j₂ τ₂ J' J hL₂ hJ' hJ
  have hDB₁ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.liftEquationIsDistinguished Vp D.cB.n D.cB.S D.cB.C _ _ W.isLift_baseChart
  have hDB₂ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.liftEquationIsDistinguished Vp D.cB.n D.cB.S D.cB.C _ _ hLB₂
  have hρ : Vp.v W.ρ = Vp.v (∏ i, W.τB i ^ D.cB.C.α i) ^ N := by rw [W.hρ, W.hπB]
  have hSim' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsSimilar Vp D.cB.C N (j₁.comp D.B.L.Φ) (j₂.comp D.B.L.Φ) (fun a => j₁ (D.B.v a))
      (fun a => j₂ (D.B.v a)) (Vp.v (∏ i, W.τB i ^ D.cB.C.α i)) := by rw [W.hπB]; exact hSim
  obtain ⟨ε, ψ, hψ, hrad, hr1, hr2⟩ := hRd hAC D.cB.C N (j₁.comp D.B.L.Φ) (j₂.comp D.B.L.Φ) W.τB τB₂
    (fun a => j₁ (D.B.v a)) (fun a => j₂ (D.B.v a)) W.ρ W.ιB hN W.isLift_baseChart hLB₂ hDB₁ hDB₂ hρ W.hcc W.ht
    (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) hSim'
  refine ⟨ε, ψ, hψ, by rw [← W.hπB]; exact hrad, ?_⟩
  have hsub : Ideal.span {(j₂.comp D.B.L.Φ) (D.cB.C.definingEquation p)} ≤ Ideal.span {j₂ (D.c.C.definingEquation p)} := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact ⟨j₂ D.B.L.v, by rw [RingHom.comp_apply, D.B.L.map_equation_eq_unit_mul, map_mul, mul_comm]⟩
  have hζξ : ψ (distinguishedPowerSeries (∏ i, W.τB i ^ D.cB.C.α i) W.h) ∈ Ideal.span {j₂ (D.c.C.definingEquation p)} := by
    have h1 := hsub (hr1 (D.cB.C.definingEquation p))
    have h2 : (j₂.comp D.B.L.Φ) (D.cB.C.definingEquation p) ∈ Ideal.span {j₂ (D.c.C.definingEquation p)} :=
      hsub (Ideal.subset_span rfl)
    rw [W.map_equation_eq_distinguishedPowerSeries] at h1
    have h3 := Ideal.sub_mem _ h2 h1
    rwa [sub_sub_cancel] at h3
  have hπB1 : Vp.v (∏ i, W.τB i ^ D.cB.C.α i) < 1 := W.isLift_baseChart.2.2
  have hζ : IsDistinguished Vp (ψ (distinguishedPowerSeries (∏ i, W.τB i ^ D.cB.C.α i) W.h)) := by
    rw [map_distinguishedPowerSeries]; exact isDistinguishedSubTeichmuller Vp _ _ hπB1
  have hξζ : j₂ (D.c.C.definingEquation p) ∈ Ideal.span {ψ (distinguishedPowerSeries (∏ i, W.τB i ^ D.cB.C.α i) W.h)} := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hζξ
    obtain ⟨u, hu⟩ := isUnitOfDistinguishedDvd Vp _ _ c hD₂ hζ (by rw [← hc, mul_comm])
    refine Ideal.mem_span_singleton'.mpr ⟨(↑u⁻¹ : WittVector p O), ?_⟩
    rw [← hc, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
  have : IsDomain (UntiltRing Vp (j₂ (D.c.C.definingEquation p))) := ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) _ hD₂).2.1
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) ⧸
      Ideal.span {distinguishedPowerSeries (∏ i, W.τB i ^ D.cB.C.α i) W.h} →+* WittVector p O ⧸ Ideal.span {j₂ (D.c.C.definingEquation p)},
      ∀ g, ψ' (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ (ψ g) := by
    refine ⟨Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (ψ : _ →+* WittVector p O)) ?_, fun g => rfl⟩
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [RingHom.comp_apply, RingHom.coe_coe, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hζξ, mul_zero]
  let F₁ : (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p}) →+* WittVector p O ⧸ Ideal.span {j₂ (D.c.C.definingEquation p)} :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp j₂) fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  let F₂ : (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p}) →+* WittVector p O ⧸ Ideal.span {j₂ (D.c.C.definingEquation p)} :=
    Ideal.Quotient.lift _ (ψ'.comp κ) fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      rw [RingHom.comp_apply, map_mul, hκFF, mul_zero, map_zero]
  have hev := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.exists_evalToField_eq_and_toQuotient_eq D W.map_equation_eq_distinguishedPowerSeries (fun a => j₁ (D.B.v a)) F₁ ψ'
    (fun r => by rw [hψ']; exact Ideal.Quotient.eq.mpr (hsub (hr1 r)))
    (fun a => by rw [hψ']; exact Ideal.Quotient.eq.mpr (hsub (hr2 a)))
  have hne : ψ' (evalToPowerSeriesQuotient D.cB.C D.cB.fch.ι W.ιB _ W.h W.map_equation_eq_distinguishedPowerSeries (fun a => j₁ (D.B.v a)) W.s0) ≠ 0 := by
    intro h0
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective
      (evalToPowerSeriesQuotient D.cB.C D.cB.fch.ι W.ιB _ W.h W.map_equation_eq_distinguishedPowerSeries (fun a => j₁ (D.B.v a)) W.s0)
    rw [← hg, hψ', Ideal.Quotient.eq_zero_iff_mem] at h0
    have h3 := (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hξζ)) h0
    have h4 := ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hζ).2.2.2.2.1 _).mpr h3
    rw [W.hs0n ε ψ hψ g hg] at h4
    exact W.ha0 (Vp.eq_zero _ h4)
  have hA : ∀ y, F₁ (D.c.fch.ι y) = F₂ (D.c.fch.ι y) := by
    intro y
    obtain ⟨d, a, hda⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.exists_mul_pow_eq_of_mem_adjoin (evalToField D) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.exists_evalToField_eq_algebraMap D) W.s0 W.num (fun i => ((W.gen i : D.c.A) : K')) W.hnum
      (y := (y : K')) (by rw [← W.chart_eq_adjoin_generator]; exact y.2)
    obtain ⟨s', h1, h2⟩ := hev W.s0
    obtain ⟨a', h3, h4⟩ := hev a
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.c.fch.ι y)
    have e1 : y * s' ^ d = a' := Subtype.ext (by rw [h3, ← hda, ← h1]; simp)
    have e2 := congrArg ψ' (hκs y s hs a d hda)
    rw [map_mul, map_pow, ← h4, ← e1, map_mul, map_mul, map_pow, map_pow, h2] at e2
    exact (mul_right_cancel₀ (pow_ne_zero d hne) e2).symm.trans (by rw [← hs]; rfl)
  obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.exists_map_monomial_eq_teichmuller_mul hL₂
  intro s g hg'
  rw [← Ideal.Quotient.eq, ← hψ', hg']
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.quotient_hom_ext_of_eq_toQuotient Vp D.c hD₂ F₁ F₂ hA hL₂.2.1 hL₂.2.2 (w := w) (congrArg (Ideal.Quotient.mk _) hw) s

end

end DistinguishedPowerSeries

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
