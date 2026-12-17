import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartCorrespondenceTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  NNReal

universe u

namespace ChartFormCorrespondence

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartFormCorrespondence.constantCoeff_teichmuller (c : O) : WittVector.constantCoeff (WittVector.teichmuller p c) = c := by
  rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartFormCorrespondence.v_le_max_of_mem_span_pair {a b x : O} (h : x ∈ Ideal.span ({a, b} : Set O)) :
    Vp.v x ≤ max (Vp.v a) (Vp.v b) := by
  obtain ⟨u, w, rfl⟩ := Ideal.mem_span_pair.1 h
  refine le_trans (Vp.v.map_add _ _) (max_le_max ?_ ?_)
  · rw [map_mul]; exact mul_le_of_le_one_left zero_le (Vp.le_one _)
  · rw [map_mul]; exact mul_le_of_le_one_left zero_le (Vp.le_one _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartFormCorrespondence.constantCoeff_mem_span_pair {a ξ x : WittVector p O} (h : x ∈ Ideal.span ({a, ξ} : Set (WittVector p O))) :
    WittVector.constantCoeff x ∈
      Ideal.span ({WittVector.constantCoeff a, WittVector.constantCoeff ξ} : Set O) := by
  obtain ⟨u, w, rfl⟩ := Ideal.mem_span_pair.1 h
  rw [map_add, map_mul, map_mul]
  exact Ideal.mem_span_pair.2 ⟨_, _, rfl⟩

variable {n : ℕ} {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartFormCorrespondence.constantCoeff_le_prod_pow {C : StrictLogChart p n S} {k : S →+* WittVector p O} {τ₀ : Fin n → O} (hL : IsLift Vp C k τ₀) :
    Vp.v (WittVector.constantCoeff (k (C.definingEquation p))) ≤ Vp.v (∏ i, τ₀ i ^ C.α i) := by
  have e : WittVector.constantCoeff (k (C.definingEquation p)) =
      -((∏ i, WittVector.constantCoeff (k (C.coord i)) ^ C.α i) * WittVector.constantCoeff (k C.g)) := by
    simp only [StrictLogChart.definingEquation, StrictLogChart.monomial, map_sub, map_mul, map_natCast, map_prod, map_pow, CharP.cast_eq_zero, zero_sub]
  rw [e, Valuation.map_neg, map_mul]
  refine le_trans (mul_le_of_le_one_right zero_le (Vp.le_one _)) ?_
  rw [map_prod, map_prod]
  refine Finset.prod_le_prod₀ (fun i _ => zero_le) (fun i _ => ?_)
  rw [map_pow, map_pow]
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, -, hw⟩ := hL.1 i hi
    rw [hw, map_mul, constantCoeff_teichmuller, map_mul]
    exact pow_le_pow_left₀ zero_le (mul_le_of_le_one_right zero_le (Vp.le_one _)) _
  · rw [C.α_zero i hi, pow_zero, pow_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartFormCorrespondence.valuation_sub_le_boundaryMonomialAt_of_corresponds {C : StrictLogChart p n S} {k : S →+* WittVector p O} {τ₀ : Fin n → O} {s1 s2 : S →+* O} (hL : IsLift Vp C k τ₀)
    (hd : IsDistinguished Vp (k (C.definingEquation p))) (hc1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp C k s1) (hc2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp C k s2) (s : S) :
    Vp.v (s2 s - s1 s) ≤ Vp.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C s1) := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  have hx1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence.valuation_prod_pow_eq_boundaryMonomialAt Vp hN hL hd hc1
  have hx2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence.valuation_prod_pow_eq_boundaryMonomialAt Vp hN hL hd hc2
  have hξ : Vp.v (WittVector.constantCoeff (k (C.definingEquation p))) ≤ Vp.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C s1) := hx1 ▸ constantCoeff_le_prod_pow hL
  have h1 := constantCoeff_mem_span_pair (hc1.2.2 s)
  have h2 := constantCoeff_mem_span_pair (hc2.2.2 s)
  simp only [map_sub, constantCoeff_teichmuller] at h1 h2
  have a1 := v_le_max_of_mem_span_pair (Vp := Vp) h1
  have a2 := v_le_max_of_mem_span_pair (Vp := Vp) h2
  rw [← hx2, hx1] at a2
  have e : s2 s - s1 s = (WittVector.constantCoeff (k s) - s1 s) - (WittVector.constantCoeff (k s) - s2 s) := by
    ring
  rw [e]
  exact le_trans (Vp.v.map_sub _ _) (max_le (a1.trans (max_le le_rfl hξ)) (a2.trans (max_le le_rfl hξ)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartFormCorrespondence.seminorm_sub_coord_le_mul (hAC : MonicPolynomialsHaveRoots Vp) {C : StrictLogChart p n S} {k : S →+* WittVector p O} {τ₀ : Fin n → O} {s1 s2 : S →+* O}
    (hL : IsLift Vp C k τ₀) (hd : IsDistinguished Vp (k (C.definingEquation p))) (hc1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp C k s1) (hc2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp C k s2)
    (l : Fin n) (hl : l ∈ C.xs) :
    Vp.v (s2 (C.coord l) - s1 (C.coord l)) ≤ Vp.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C s1) * Vp.v (s1 (C.coord l)) := by
  obtain ⟨-, h2⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.correspondenceDistanceOfUniformNear Vp n S hAC C k k τ₀ τ₀ s1 s2 hL hL hd hd hc1 hc2
  have hsc := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.isNear_self Vp C k
  have h0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.chartDistance_self Vp C k
  have e := h2 hsc (by rw [h0]; exact zero_lt_one)
  rw [h0, max_eq_right zero_le] at e
  have hdB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.tiltDist Vp C s1 s2 ≤ Vp.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C s1) := by rw [e]; exact le_max_left _ _
  have hterm : Vp.v (s2 (C.coord l) - s1 (C.coord l)) / Vp.v (s1 (C.logFactor l)) ≤ Vp.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C s1) :=
    le_trans (Finset.le_sup (f := fun i => Vp.v (s2 (C.coord i) - s1 (C.coord i)) / Vp.v (s1 (C.logFactor i)))
      (Finset.mem_univ l)) hdB
  have hν : C.logFactor l = C.coord l := if_pos hl
  rw [hν] at hterm
  have hne : s1 (C.coord l) ≠ 0 := fun h0 => hc1.1.1 (by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [h0]; exact zero_pow (by have := C.α_pos l hl; omega)))
  have hpos : 0 < Vp.v (s1 (C.coord l)) := pos_iff_ne_zero.2 fun h => hne (Vp.eq_zero _ h)
  rwa [div_le_iff₀ hpos] at hterm

end ChartFormCorrespondence

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
