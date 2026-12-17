import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.IdealNormConstantOfSubalgebraLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.UntiltChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfUntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace UntiltFieldNorm
theorem v_constantCoeff_lt_one_of_mem_span (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hd : IsDistinguished V ξ) {a : WittVector p O}
    (ha : a ∈ Ideal.span {ξ}) :
    V.v (WittVector.constantCoeff a) < 1 := by
  have h0 := ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hd).2.2.2.2.1 a).2 ha
  exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftNorm.untiltNorm_lt_one_iff hd a).1 (by rw [h0]; exact zero_lt_one)

theorem untiltNorm_neg (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hd : IsDistinguished V ξ) (x : WittVector p O) :
    untiltNorm V ξ (-x) = untiltNorm V ξ x := by
  obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hd
  rw [← neg_one_mul, hmul, hunit _ isUnit_one.neg, one_mul]

theorem untiltNorm_sub_le_max (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hd : IsDistinguished V ξ) (x y : WittVector p O) :
    untiltNorm V ξ (x - y) ≤ max (untiltNorm V ξ x) (untiltNorm V ξ y) := by
  rw [sub_eq_add_neg, ← untiltNorm_neg V hd y]
  exact (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hd).2.2.1 _ _

theorem untiltNorm_mul_le (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hd : IsDistinguished V ξ) (x y : WittVector p O) :
    untiltNorm V ξ (x * y) ≤ untiltNorm V ξ x := by
  obtain ⟨-, hmul, -, -, -, h1, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hd
  rw [hmul]
  exact mul_le_of_le_one_right bot_le (h1 y)
end UntiltFieldNorm

theorem existsPolydiscLift_of_existsPolydiscPoint (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ)
    (hEP : ExistsPolydiscPointAgreeingOnSubalgebra V Λ kb hB) : ExistsPolydiscLiftAgreeingOnSubalgebra V Λ kb hB := by
  intro hAC K Kh Kb _ _ _ _ _ _ _ _ _ jj r F T ι X Th r₀ D zc x γ hD hzc hprod hr₀ hx hα hTh
  obtain ⟨I, hI, hE⟩ := hEP hAC K Kh Kb jj r F T ι X Th r₀ D zc x γ hD hzc hprod hr₀ hx hα hTh
  refine ⟨I, hI, fun P Q j j' hP hQ hQR hpoly => ?_⟩
  obtain ⟨P'', hξ, hR'', hsub, hag, hle1, hpi0, hpi1, ⟨ϖ, hϖ, hres⟩, hdist⟩ := hE P Q j j' hP hQ hQR hpoly
  have hd'' : IsDistinguished V P''.ξ := P''.dist
  have hC := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V _ hd''
  have : IsDomain (UntiltRing V P''.ξ) := hC.2.1
  obtain ⟨j'', hj''⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsChartLiftOfUntiltPoint_of_frobeniusLiftBase V Λ Kh kb Kb hB hAC T.red D P'' (T.compat D hD) hsub hle1 hpi0 hpi1
  have hspan : Ideal.span {j'' (D.C.definingEquation p)} = Ideal.span {P''.ξ} := hj''.2.2.2.1
  have hdj : IsDistinguished V (j'' (D.C.definingEquation p)) := hj''.2.2.1
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd''
  set u := untiltNorm V P''.ξ (j'' D.C.monomial) with hu_def
  have hu1 : u < 1 := by
    have h := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_uniformizer_of_isChartLift V D P'' j'' hj'').2.2
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.untiltNorm_congr_span V hspan] at h
    exact_mod_cast h
  have hr1 : max (V.v ϖ) u < 1 := max_lt hϖ hu1
  have hjx : untiltNorm V P''.ξ (j D.C.monomial) ≤ max (V.v ϖ) u := by
    obtain ⟨a', ha', hav'⟩ := hres D.πR D.C.monomial (hsub D.πR) D.hπ.symm
    have hl := hj''.2.2.2.2 D.πR D.C.monomial D.hπ.symm
    have e1 : Ideal.Quotient.mk (Ideal.span {P''.ξ}) (j'' D.C.monomial) = Ideal.Quotient.mk _ a' :=
      IsFractionRing.injective (UntiltRing V P''.ξ) (UntiltField V P''.ξ) (hl.symm.trans ha')
    have ea : untiltNorm V P''.ξ a' = u := (hN.2.2.2.2.2.2.1 _ _ (Ideal.Quotient.eq.1 e1)).symm
    have e2 : j D.C.monomial = a' - (a' - j D.C.monomial) := by ring
    rw [e2]
    refine (UntiltFieldNorm.untiltNorm_sub_le_max V hd'' _ _).trans (max_le ?_ ?_)
    · rw [ea]; exact le_max_right _ _
    · exact hav'.trans (le_max_left _ _)
  have hnear : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V D.C j j'' := by
    refine ChartDistance.isNear_of_untiltNorm_sub_le V hdj hr1 (fun s => ?_)
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.untiltNorm_congr_span V hspan]
    obtain ⟨z, y, hzy⟩ := (D.modπ 1).1 s
    set s0 := s - D.C.monomial ^ 1 * y with hs0def
    have hs0 : Ideal.Quotient.mk (Ideal.span {D.C.definingEquation p}) s0 = D.ι z := by
      rw [hs0def, map_sub, ← hzy]; ring
    obtain ⟨a, ha, hav⟩ := hres z s0 (hsub z) hs0
    have hl := hj''.2.2.2.2 z s0 hs0
    have e1 : Ideal.Quotient.mk (Ideal.span {P''.ξ}) (j'' s0) = Ideal.Quotient.mk _ a :=
      IsFractionRing.injective (UntiltRing V P''.ξ) (UntiltField V P''.ξ) (hl.symm.trans ha)
    have v1 : untiltNorm V P''.ξ (j'' s0 - a) = 0 := (hN.2.2.2.2.1 _).2 (Ideal.Quotient.eq.1 e1)
    have es : s = s0 + D.C.monomial ^ 1 * y := by rw [hs0def]; ring
    have e2 : j'' s - j s = ((j'' s0 - a) + (a - j s0)) +
        (j'' D.C.monomial * j'' y - j D.C.monomial * j y) := by
      rw [es]; simp only [map_add, map_mul, map_pow, pow_one]; ring
    rw [e2]
    refine (hN.2.2.1 _ _).trans (max_le ((hN.2.2.1 _ _).trans (max_le ?_ ?_)) ?_)
    · rw [v1]; exact bot_le
    · exact hav.trans (le_max_left _ _)
    · refine (UntiltFieldNorm.untiltNorm_sub_le_max V hd'' _ _).trans (max_le ?_ ?_)
      · exact (UntiltFieldNorm.untiltNorm_mul_le V hd'' _ _).trans (le_max_right _ _)
      · exact (UntiltFieldNorm.untiltNorm_mul_le V hd'' _ _).trans hjx
  refine ⟨P'', j'', hj'', hR'', ⟨hnear, fun l => ?_⟩, hξ, hag⟩
  have hl := hj''.2.2.2.2 (x l) (D.C.coord l) (hx l).symm
  have hdl := hdist l (x l) (hsub (x l)) (hx l)
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.untiltNorm_congr_span V hspan, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.untiltNorm_congr_span V hspan, ← hC.1,
    ← hC.2.2.2.2.2.1, map_sub, map_sub]
  rw [hl] at hdl
  exact hdl

theorem idealNormConstantOnPolydisc_of_existsPolydiscPoint (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ)
    (hBΛ : ChartAxioms Λ) (hVa : VarietyProperties Λ) (hId : IdealSheafProperties Λ) (hPF : ValuativePointProperties Λ) (hEP : ExistsPolydiscPointAgreeingOnSubalgebra V Λ kb hB) : IdealNormConstantOnPolydisc V Λ kb hB :=
  idealNormConstantOnPolydisc_of_liftAgreeingOnSubalgebra V Λ kb hB hBΛ hVa hId hPF (existsPolydiscLift_of_existsPolydiscPoint V Λ kb hB hEP)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
