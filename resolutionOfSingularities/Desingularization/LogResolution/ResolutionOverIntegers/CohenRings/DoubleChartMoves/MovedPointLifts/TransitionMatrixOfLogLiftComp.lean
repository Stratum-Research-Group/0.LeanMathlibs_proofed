import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.ConstantCoeffMonomialSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.TransitionMatrixExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedRingAway
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ChartToQuotientPrimality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TeichmullerCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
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

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.reductionModPMonomial_eq_mk {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K}
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {a : c.A} {s : c.S} (h : Ideal.Quotient.mk _ s = c.fch.ι a) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.reductionModPMonomial c a = Ideal.Quotient.mk _ s := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.reductionModPMonomial, RingHom.comp_apply, ← h]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.existsTransitionMatrixOfBaseTransition_of_logLiftCompIsLift (k : Type u) [CommRing k] (hH : Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.ExistsHomogeneousDenominator.{u})
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LogLiftCompIsLift.{u}) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ExistsTransitionMatrixOfBaseTransition k := by
  intro K K' _ _ _ _ _ _ _ _ p _ κ _ _ red mt t F₀ N l X' V O _ _ _ Vp hN hp hB0 hk hAC hStd r₁ r₂ R₁ R₂ R D₁ D₂ h1 h2 hz
    h hA Jb mb hh hu hJ
  classical
  let 𝒢₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedModPowers D₁.c.S D₁.c.C.completionIdeal l := ⟨D₁.𝒢.𝒜, D₁.𝒢.graded, D₁.𝒢.closed⟩
  obtain ⟨b, w, hbA, hbw, hbU, hcov⟩ := hH k K' l X'.F.G D₁.c.A D₂.c.A R D₂.c.chart D₁.inv D₂.inv h1 h2
  obtain ⟨d', hd'w, hd'⟩ := D₁.hσ.1 w ⟨b, hbA⟩ hbw
  obtain ⟨sA, hsA⟩ := Ideal.Quotient.mk_surjective (D₁.cB.fch.ι hA)
  obtain ⟨a₀, ha₀, ha₀ι⟩ := D₁.hΦ hA sA hsA
  have hΦh : (Ideal.Quotient.mk _ (D₁.B.L.Φ h) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.QuotientPMonomial p D₁.c.C) = Ideal.Quotient.mk _ (D₁.B.L.Φ sA) := by
    rw [reductionModPMonomial_eq_mk D₁.cB hsA, Ideal.Quotient.eq, Ideal.mem_span_pair] at hh
    obtain ⟨x, y, e⟩ := hh
    rw [Ideal.Quotient.eq, ← map_sub, ← e, map_add, map_mul, map_mul, map_natCast, D₁.B.L.hπ, Ideal.mem_span_pair]
    exact ⟨D₁.B.L.Φ x, D₁.B.L.Φ y * D₁.B.L.wπ, by ring⟩
  have hw0 : ∀ sB, ∃ s₀ ∈ D₁.𝒢.𝒜 0, s₀ - D₁.B.L.Φ sB ∈ D₁.c.C.completionIdeal := by
    intro sB
    obtain ⟨a, sa, hsa, y, z, rfl⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.exists_eq_add_monomial_mul_add_definingEquation_mul D₁.cB.fch sB
    obtain ⟨a', h1', h2'⟩ := D₁.hΦ a sa hsa
    obtain ⟨s₀, hs₀, e⟩ := D₁.hσ.1 0 a' (by rw [h1']; exact X'.deg0 _)
    refine ⟨s₀, hs₀, ?_⟩
    have hF := (Ideal.span_singleton_le_iff_mem _).2 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.definingEquation_mem_completionIdeal D₁.c.C)
    have hx : D₁.c.C.monomial ∈ D₁.c.C.completionIdeal := Ideal.subset_span (by simp)
    have e2 : s₀ - D₁.B.L.Φ (sa + D₁.cB.C.monomial * y + D₁.cB.C.definingEquation p * z) = (s₀ - D₁.B.L.Φ sa) -
        D₁.c.C.monomial * (D₁.B.L.wπ * D₁.B.L.Φ y) - D₁.c.C.definingEquation p * (D₁.B.L.v * D₁.B.L.Φ z) := by
      rw [map_add, map_add, map_mul, map_mul, D₁.B.L.map_equation_eq_unit_mul, StrictLogChart.monomial, D₁.B.L.hπ, StrictLogChart.monomial]; ring
    rw [e2]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ (hF (Ideal.Quotient.eq.1 (e.trans h2'))) (Ideal.mul_mem_right _ _ hx))
      (Ideal.mul_mem_right _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.definingEquation_mem_completionIdeal D₁.c.C))
  obtain ⟨s₀, hs₀0, hσs₀⟩ := hw0 h
  choose S₀ hS₀0 hσS₀ using fun i j => hw0 (Jb i j)
  refine ⟨s₀ * d', fun i j => S₀ i j * d' ^ mb, mb, w, ?_, ⟨a₀ * ⟨b, hbA⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa using Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion.GradingModPowers.mul_mem_homogeneous 𝒢₀ hs₀0 hd'w
  · rw [map_mul, map_mul, (Ideal.Quotient.eq.2 hσs₀ : (Ideal.Quotient.mk _ s₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.QuotientPMonomial p D₁.c.C) = _), hΦh, reductionModPMonomial_eq_mk D₁.c ha₀ι.symm, reductionModPMonomial_eq_mk D₁.c hd']
  · change IsUnitIn R ((a₀ : K') * b)
    rw [ha₀]
    exact ⟨R.mul_mem hu.1 hbU.1, mul_ne_zero hu.2.1 hbU.2.1, by rw [mul_inv]; exact R.mul_mem hu.2.2 hbU.2.2⟩
  · intro a₂
    obtain ⟨a, haA, e, hae⟩ := hcov _ a₂.2
    refine ⟨⟨a, haA⟩ * a₀ ^ e, e, ?_⟩
    change (a₂ : K') * ((a₀ : K') * b) ^ e = a * (a₀ : K') ^ e
    rw [← hae]
    ring
  · intro i j
    simpa using Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion.GradingModPowers.mul_mem_homogeneous 𝒢₀ (hS₀0 i j) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAwayLocalization.pow_mem_homogeneous 𝒢₀ hd'w mb)
  · intro hAC' P j₁ τ₁ j₂ τ₂ hP₁ hP₂ hUd β β' hcong jb jb' hjb hjb' hdb hdb' Q τb j'' τ'' hQ1 hQ2
    obtain ⟨τB1, hB1, hv1⟩ := hL k K K' p F₀.π F₀.X (pullback X'.F.X X'.F.π) V O Vp t D₁.c D₁.cB D₁.B.L D₁.hΦ P j₁ τ₁ hP₁
    obtain ⟨τB2, hB2, hv2⟩ := hL k K K' p F₀.π F₀.X (pullback X'.F.X X'.F.π) V O Vp t D₂.c D₂.cB D₂.B.L D₂.hΦ P j₂ τ₂ hP₂
    have hmod : ∀ x y : D₁.c.S, x - y ∈ D₁.c.C.completionIdeal → WittVector.constantCoeff (j₁ x) - WittVector.constantCoeff (j₁ y) ∈
        Ideal.span {∏ i, τ₁ i ^ D₁.c.C.α i} := by
      intro x y hxy
      obtain ⟨u, z, hz⟩ := Ideal.mem_span_pair.1 hxy
      obtain ⟨W, -, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CoordinatePowerUnits.exists_isUnit_prod_coord_pow_eq_teichmuller_mul hP₁.2.1
      have hT : ∀ x : O, WittVector.constantCoeff (WittVector.teichmuller p x) = x :=
        fun x => WittVector.teichmuller_coeff_zero p x
      rw [← map_sub, ← map_sub, ← hz, StrictLogChart.monomial]
      simp only [map_add, map_mul, map_natCast, CharP.cast_eq_zero, mul_zero, zero_add]
      rw [hW, map_mul, hT]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    have hUnit : IsUnit ((j₁.comp D₁.B.L.Φ) h) := by
      rw [RingHom.comp_apply]
      have hs : IsUnit (WittVector.constantCoeff (j₁ s₀)) := by
        rw [map_mul] at hUd; exact (isUnit_of_mul_isUnit_left hUd).map _
      have hv1 : Vp.v (WittVector.constantCoeff (j₁ s₀)) = 1 := by
        obtain ⟨u, hu⟩ := hs
        have hm := congrArg Vp.v u.mul_inv
        rw [map_mul, map_one, hu] at hm
        refine le_antisymm (Vp.le_one _) ?_
        calc (1 : ℝ≥0) = _ := hm.symm
          _ ≤ Vp.v (WittVector.constantCoeff (j₁ s₀)) * 1 := mul_le_mul_of_nonneg_left (Vp.le_one _) (by positivity)
          _ = _ := mul_one _
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (hmod s₀ (D₁.B.L.Φ h) hσs₀)
      have hsm : Vp.v (z * ∏ i, τ₁ i ^ D₁.c.C.α i) < Vp.v (WittVector.constantCoeff (j₁ s₀)) := by
        rw [hv1, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (Vp.le_one z)) hP₁.2.1.2.2
      have hc : Vp.v (WittVector.constantCoeff (j₁ (D₁.B.L.Φ h))) = 1 := by
        have he : WittVector.constantCoeff (j₁ (D₁.B.L.Φ h)) =
            WittVector.constantCoeff (j₁ s₀) - z * ∏ i, τ₁ i ^ D₁.c.C.α i := by rw [hz]; ring
        rw [he, Valuation.map_sub_eq_of_lt_left _ hsm, hv1]
      have hc0 : IsUnit ((j₁ (D₁.B.L.Φ h)).coeff 0) := by
        apply isUnit_of_dvd_one
        apply Vp.dvd_of_le
        rw [← WittVector.constantCoeff_apply, hc, map_one]
      obtain ⟨u, hu⟩ := hc0
      exact (WittVector.mkUnit hu.symm).isUnit
    have hcong' : ∀ i, WittVector.constantCoeff ((j₁.comp D₁.B.L.Φ) h) ^ mb * β' i -
        ∑ j, WittVector.constantCoeff ((j₁.comp D₁.B.L.Φ) (Jb i j)) * β j ∈ Ideal.span {∏ i, τ₁ i ^ D₁.c.C.α i} := by
      intro i
      have hdU : IsUnit (Ideal.Quotient.mk (Ideal.span {∏ i, τ₁ i ^ D₁.c.C.α i})
          (WittVector.constantCoeff (j₁ d'))) := by
        rw [map_mul] at hUd; exact ((isUnit_of_mul_isUnit_right hUd).map _).map _
      have e1 : Ideal.Quotient.mk (Ideal.span {∏ i, τ₁ i ^ D₁.c.C.α i}) (WittVector.constantCoeff (j₁ s₀)) =
          Ideal.Quotient.mk _ (WittVector.constantCoeff (j₁ (D₁.B.L.Φ h))) :=
        Ideal.Quotient.eq.mpr (hmod _ _ hσs₀)
      have e2 : ∀ j, Ideal.Quotient.mk (Ideal.span {∏ i, τ₁ i ^ D₁.c.C.α i}) (WittVector.constantCoeff (j₁ (S₀ i j))) =
          Ideal.Quotient.mk _ (WittVector.constantCoeff (j₁ (D₁.B.L.Φ (Jb i j)))) :=
        fun j => Ideal.Quotient.eq.mpr (hmod _ _ (hσS₀ i j))
      have h1 := hcong i
      rw [← Ideal.Quotient.eq_zero_iff_mem] at h1 ⊢
      simp only [RingHom.comp_apply, map_sub, map_mul, map_pow, map_sum] at h1 ⊢
      rw [← e1]
      simp only [← e2]
      refine (hdU.pow mb).mul_left_cancel ?_
      rw [mul_zero, ← h1, mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    exact hJ hAC' P (j₁.comp D₁.B.L.Φ) τB1 (j₂.comp D₂.B.L.Φ) τB2 (∏ i, τ₁ i ^ D₁.c.C.α i) hB1 hB2 hUnit hv1.symm
      β β' hcong' jb jb' hjb hjb' hdb hdb' Q τb j'' τ'' hQ1 hQ2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
