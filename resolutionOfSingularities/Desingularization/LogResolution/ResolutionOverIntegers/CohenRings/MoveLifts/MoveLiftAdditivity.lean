import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointSurjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftAdditive end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftAdditive
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal

universe u w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
open WittVector

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.exists_eq_teichmuller_coeff_zero_add_p_mul (z : WittVector p O) :
    ∃ w : WittVector p O, z = teichmuller p (z.coeff 0) + (p : WittVector p O) * w := by
  set y := z - teichmuller p (z.coeff 0) with hy
  have hy0 : y.coeff 0 = 0 := by
    have h := (constantCoeff (p := p) (R := O)).map_sub z (teichmuller p (z.coeff 0))
    simp only [constantCoeff_apply, teichmuller_coeff_zero, sub_self] at h
    rw [hy]; exact h
  set y' : WittVector p O := WittVector.mk p (fun n => y.coeff (n + 1))
  have hV : verschiebung y' = y := by
    ext n
    cases n with
    | zero => rw [verschiebung_coeff_zero, hy0]
    | succ n => rw [verschiebung_coeff_succ]
  obtain ⟨w, hw⟩ := (frobenius_bijective p O).surjective y'
  refine ⟨w, ?_⟩
  have h2 := verschiebung_frobenius w
  rw [hw, hV] at h2
  rw [mul_comm, ← h2, hy]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.exists_teichmuller_add_sub_eq_p_mul (a b : O) : ∃ w : WittVector p O,
    WittVector.teichmuller p (a + b) - WittVector.teichmuller p a - WittVector.teichmuller p b
      = (p : WittVector p O) * w := by
  obtain ⟨w, hw⟩ := exists_eq_teichmuller_coeff_zero_add_p_mul (p := p)
    (WittVector.teichmuller p (a + b) - WittVector.teichmuller p a - WittVector.teichmuller p b)
  have h0 : (WittVector.teichmuller p (a + b) - WittVector.teichmuller p a
      - WittVector.teichmuller p b).coeff 0 = 0 := by
    have h := (constantCoeff (p := p) (R := O)).map_sub
      (WittVector.teichmuller p (a + b) - WittVector.teichmuller p a) (WittVector.teichmuller p b)
    have h' := (constantCoeff (p := p) (R := O)).map_sub
      (WittVector.teichmuller p (a + b)) (WittVector.teichmuller p a)
    simp only [constantCoeff_apply, teichmuller_coeff_zero] at h h'
    rw [h, h']; ring
  rw [h0, teichmuller_zero, zero_add] at hw
  exact ⟨w, hw⟩

end

variable {nB : ℕ} {SB : Type w'} [CommRing SB]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.map_logFactor_eq_of_isMoveLift (V : PerfectCompleteValuation p O) (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (N : ℕ)
    (j j₁ : SB →+* WittVector p O) (β : Fin nB → O)
    (h : IsMoveLift V CB N j β j₁) (i : Fin nB) :
    j₁ (CB.logFactor i) = j (CB.logFactor i) * (1 + j (∏ m, CB.coord m ^ (N * CB.α m)) *
      (if i ∈ CB.xs then WittVector.teichmuller p (β i) else 0)) := by
  by_cases hi : i ∈ CB.xs
  · rw [if_pos hi]
    have e : CB.logFactor i = CB.coord i := by simp only [StrictLogChart.logFactor, if_pos hi]
    rw [e, h.2 i, e]; ring
  · rw [if_neg hi]
    simp only [StrictLogChart.logFactor, if_neg hi, map_one]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.exists_map_monomial_pow_eq_of_isMoveLift (V : PerfectCompleteValuation p O) (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (N : ℕ)
    (j j₁ : SB →+* WittVector p O) (β : Fin nB → O)
    (h : IsMoveLift V CB N j β j₁) : ∃ b : WittVector p O, j₁ (∏ m, CB.coord m ^ (N * CB.α m)) =
      j (∏ m, CB.coord m ^ (N * CB.α m)) * (1 + j (∏ m, CB.coord m ^ (N * CB.α m)) * b) := by
  set P := j (∏ m, CB.coord m ^ (N * CB.α m)) with hP
  let f : Fin nB → WittVector p O := fun m =>
    if m ∈ CB.xs then 1 + P * WittVector.teichmuller p (β m) else 1
  have key : ∀ m, j₁ (CB.coord m) ^ (N * CB.α m) = j (CB.coord m) ^ (N * CB.α m) * f m ^ (N * CB.α m) := by
    intro m
    by_cases hm : m ∈ CB.xs
    · rw [← mul_pow]; congr 1
      simp only [f, if_pos hm]
      rw [h.2 m]; simp only [StrictLogChart.logFactor, if_pos hm]; ring
    · rw [CB.α_zero m hm]; simp
  have hprod : j₁ (∏ m, CB.coord m ^ (N * CB.α m)) = P * ∏ m, f m ^ (N * CB.α m) := by
    rw [hP, map_prod, map_prod]
    simp_rw [map_pow, key]
    exact Finset.prod_mul_distrib
  let I : Ideal (WittVector p O) := Ideal.span {P}
  have hU : Ideal.Quotient.mk I (∏ m, f m ^ (N * CB.α m)) = Ideal.Quotient.mk I 1 := by
    rw [map_prod, map_one]
    refine Finset.prod_eq_one fun m _ => ?_
    rw [map_pow]
    by_cases hm : m ∈ CB.xs
    · simp only [f, if_pos hm]
      rw [map_add, map_one, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
        zero_mul, add_zero, one_pow]
    · simp [f, hm]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp hU)
  refine ⟨b, ?_⟩
  rw [hprod]
  linear_combination (-P) * hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.isNear_trans {V : PerfectCompleteValuation p O} {n : ℕ} {S : Type w'} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S}
    {j j' j'' : S →+* WittVector p O}
    (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j') (h' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j' j'') : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j'' := by
  obtain ⟨ϖ₁, h1, hs1⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.exists_sub_mem_span_of_isNear h
  obtain ⟨ϖ₂, h2, hs2⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.exists_sub_mem_span_of_isNear h'
  have key : ∀ ϖ : O, V.v ϖ₁ ≤ V.v ϖ → V.v ϖ₂ ≤ V.v ϖ → V.v ϖ < 1 → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j'' := by
    intro ϖ hle1 hle2 hlt
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span ϖ hlt fun s => ?_
    have hI2 : Ideal.span ({WittVector.teichmuller p ϖ₂, j'' (C.definingEquation p)} : Set (WittVector p O)) ≤
        Ideal.span ({WittVector.teichmuller p ϖ, j'' (C.definingEquation p)} : Set (WittVector p O)) := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.teichmuller_mem_span_of_le V hle2 _, Ideal.subset_span (by simp)⟩
    have hFF : j' (C.definingEquation p) ∈ Ideal.span ({WittVector.teichmuller p ϖ, j'' (C.definingEquation p)} : Set (WittVector p O)) := by
      have e : j' (C.definingEquation p) = j'' (C.definingEquation p) - (j'' (C.definingEquation p) - j' (C.definingEquation p)) := by ring
      rw [e]
      exact Ideal.sub_mem _ (Ideal.subset_span (by simp)) (hI2 (hs2 (C.definingEquation p)))
    have hI1 : Ideal.span ({WittVector.teichmuller p ϖ₁, j' (C.definingEquation p)} : Set (WittVector p O)) ≤
        Ideal.span ({WittVector.teichmuller p ϖ, j'' (C.definingEquation p)} : Set (WittVector p O)) := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.teichmuller_mem_span_of_le V hle1 _, hFF⟩
    have e : j'' s - j s = (j'' s - j' s) + (j' s - j s) := by ring
    rw [e]
    exact Ideal.add_mem _ (hI2 (hs2 s)) (hI1 (hs1 s))
  rcases le_total (V.v ϖ₁) (V.v ϖ₂) with hle | hle
  · exact key ϖ₂ hle le_rfl h2
  · exact key ϖ₁ le_rfl hle h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.isLift_of_isMoveLift (V : PerfectCompleteValuation p O) (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (N : ℕ)
    (j j' : SB →+* WittVector p O) (τ β : Fin nB → O)
    (hN : 1 ≤ N) (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j τ) (h : IsMoveLift V CB N j β j') :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j' τ := by
  obtain ⟨W, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.exists_unit_map_monomial_pow_eq_teichmuller_mul V CB N j τ hj
  have hlt := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.v_prod_pow_exponent_pow_lt_one V CB j τ hj N hN
  refine ⟨fun i hi => ?_, hj.2.1, hj.2.2⟩
  obtain ⟨w, hw, he⟩ := hj.1 i hi
  refine ⟨w * (1 + WittVector.teichmuller p ((∏ i, τ i ^ CB.α i) ^ N) *
      ((W : WittVector p O) * WittVector.teichmuller p (β i))),
    hw.mul (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.isUnit_one_add_teichmuller_mul V _ hlt _), ?_⟩
  rw [h.2 i, hW]
  have e : CB.logFactor i = CB.coord i := by simp only [StrictLogChart.logFactor, if_pos hi]
  rw [e, he]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.untiltNorm_p_le_of_isLift (V : PerfectCompleteValuation p O) (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (j : SB →+* WittVector p O)
    (τ : Fin nB → O)
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j τ) (hD : IsDistinguished V (j (CB.definingEquation p))) :
    untiltNorm V (j (CB.definingEquation p)) (p : WittVector p O) ≤ V.v (∏ i, τ i ^ CB.α i) := by
  obtain ⟨hTm, hmul, -, -, -, hle1, hcongr, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD
  obtain ⟨W, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.exists_unit_map_monomial_pow_eq_teichmuller_mul V CB 1 j τ hj
  have e : (p : WittVector p O) - j (∏ m, CB.coord m ^ (1 * CB.α m)) * j CB.g ∈ Ideal.span {j (CB.definingEquation p)} := by
    have h : j (CB.definingEquation p) = (p : WittVector p O) - j (∏ m, CB.coord m ^ (1 * CB.α m)) * j CB.g := by
      simp only [StrictLogChart.definingEquation, StrictLogChart.monomial, map_sub, map_natCast, map_mul, one_mul]
    rw [← h]; exact Ideal.mem_span_singleton_self _
  rw [hcongr _ _ e, hmul, hW, hmul, hTm, hunit _ W.isUnit, mul_one, pow_one]
  exact mul_le_of_le_one_right zero_le (hle1 _)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal

universe u w'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.moveLiftAdditive {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) (nB : ℕ) (SB : Type w') [CommRing SB] : MoveLiftAdditive V nB SB := by
  intro _ CB N l j j₁ j₂ j₃ τ β β' g hN hj _ _ h1 h2 h3 _ _ hD3
  obtain ⟨W, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.exists_unit_map_monomial_pow_eq_teichmuller_mul V CB N j τ hj
  have hlt := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.v_prod_pow_exponent_pow_lt_one V CB j τ hj N hN
  have hunitX : ∀ y, IsUnit (1 + j (∏ m, CB.coord m ^ (N * CB.α m)) * y) := fun y => by
    rw [hW, mul_assoc]; exact Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.isUnit_one_add_teichmuller_mul V _ hlt _
  obtain ⟨b1, hb1⟩ := MoveLiftAdditive.exists_map_monomial_pow_eq_of_isMoveLift V CB N j j₁ β h1
  obtain ⟨hTm, hmul, hadd, -, hzero, hle1, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD3
  have hpn := MoveLiftAdditive.untiltNorm_p_le_of_isLift V CB j₃ τ (MoveLiftAdditive.isLift_of_isMoveLift V CB N j j₃ τ (β + β') hN hj h3) hD3
  have hX : untiltNorm V (j₃ (CB.definingEquation p)) (j (∏ m, CB.coord m ^ (N * CB.α m))) = V.v (∏ i, τ i ^ CB.α i) ^ N := by
    rw [hW, hmul, hTm, hunit _ W.isUnit, mul_one, map_pow]
  refine ⟨?_, ?_, ?_⟩
  · have hL1 := MoveLiftAdditive.isLift_of_isMoveLift V CB N j j₁ τ β hN hj h1
    have hL2 := MoveLiftAdditive.isLift_of_isMoveLift V CB N j₁ j₂ τ β' hN hL1 h2
    exact MoveLiftAdditive.isNear_trans (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_symm (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V nB SB CB j τ hj)
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V nB SB CB j₂ τ hL2) (MoveLiftAdditive.isNear_trans h1.1 h2.1)) h3.1
  · unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
    refine Finset.sup_le fun i _ => ?_
    have hn1 := MoveLiftAdditive.map_logFactor_eq_of_isMoveLift V CB N j j₁ β h1 i
    have hn2 := MoveLiftAdditive.map_logFactor_eq_of_isMoveLift V CB N j₁ j₂ β' h2 i
    set a1 : WittVector p O := if i ∈ CB.xs then WittVector.teichmuller p (β i) else 0
    set a2 : WittVector p O := if i ∈ CB.xs then WittVector.teichmuller p (β' i) else 0
    have hu := (hunitX a1).mul (hunitX ((1 + j (∏ m, CB.coord m ^ (N * CB.α m)) * b1) * a2))
    have hj2ν : j₂ (CB.logFactor i) = j (CB.logFactor i) * ((1 + j (∏ m, CB.coord m ^ (N * CB.α m)) * a1) *
        (1 + j (∏ m, CB.coord m ^ (N * CB.α m)) * ((1 + j (∏ m, CB.coord m ^ (N * CB.α m)) * b1) * a2))) := by
      rw [hn2, hb1, hn1]; ring
    have hnorm2 : untiltNorm V (j₃ (CB.definingEquation p)) (j₂ (CB.logFactor i)) = untiltNorm V (j₃ (CB.definingEquation p)) (j (CB.logFactor i)) := by
      rw [hj2ν, hmul, hunit _ hu, mul_one]
    obtain ⟨w, hw⟩ := MoveLiftAdditive.exists_teichmuller_add_sub_eq_p_mul (p := p) (β i) (β' i)
    have hP : j₁ (CB.logFactor i) * j₁ (∏ m, CB.coord m ^ (N * CB.α m)) = j (CB.logFactor i) * j (∏ m, CB.coord m ^ (N * CB.α m)) *
        (1 + j (∏ m, CB.coord m ^ (N * CB.α m)) * (a1 + b1 + j (∏ m, CB.coord m ^ (N * CB.α m)) * a1 * b1)) := by
      rw [hn1, hb1]; ring
    have e3 := h3.2 i
    have e2 := h2.2 i
    have e1 := h1.2 i
    simp only [Pi.add_apply] at e3
    have hD : j₃ (CB.coord i) - j₂ (CB.coord i) = j (CB.logFactor i) * j (∏ m, CB.coord m ^ (N * CB.α m)) *
        ((p : WittVector p O) * w + j (∏ m, CB.coord m ^ (N * CB.α m)) *
          (-((a1 + b1 + j (∏ m, CB.coord m ^ (N * CB.α m)) * a1 * b1) * WittVector.teichmuller p (β' i)))) := by
      linear_combination e3 - e2 - e1 + (j (CB.logFactor i) * j (∏ m, CB.coord m ^ (N * CB.α m))) * hw -
        WittVector.teichmuller p (β' i) * hP
    have hπ1 : V.v (∏ i, τ i ^ CB.α i) ^ N ≤ V.v (∏ i, τ i ^ CB.α i) :=
      pow_le_of_le_one zero_le (V.le_one _) (by omega)
    have hM : untiltNorm V (j₃ (CB.definingEquation p)) ((p : WittVector p O) * w + j (∏ m, CB.coord m ^ (N * CB.α m)) *
          (-((a1 + b1 + j (∏ m, CB.coord m ^ (N * CB.α m)) * a1 * b1) * WittVector.teichmuller p (β' i))))
        ≤ V.v (∏ i, τ i ^ CB.α i) := by
      refine (hadd _ _).trans (max_le ?_ ?_)
      · rw [hmul]; exact (mul_le_of_le_one_right zero_le (hle1 _)).trans hpn
      · rw [hmul, hX]; exact (mul_le_of_le_one_right zero_le (hle1 _)).trans hπ1
    rw [hnorm2, hD, hmul, hmul, hX]
    by_cases h0 : untiltNorm V (j₃ (CB.definingEquation p)) (j (CB.logFactor i)) = 0
    · rw [h0]; simp
    · rw [div_le_iff₀ (pos_of_ne_zero h0)]
      calc untiltNorm V (j₃ (CB.definingEquation p)) (j (CB.logFactor i)) * V.v (∏ i, τ i ^ CB.α i) ^ N * _
          ≤ untiltNorm V (j₃ (CB.definingEquation p)) (j (CB.logFactor i)) * V.v (∏ i, τ i ^ CB.α i) ^ N * V.v (∏ i, τ i ^ CB.α i) := by
            gcongr
        _ = V.v (∏ i, τ i ^ CB.α i) ^ (N + 1) * untiltNorm V (j₃ (CB.definingEquation p)) (j (CB.logFactor i)) := by ring
  · intro a
    rw [sub_self, (hzero 0).mpr (Ideal.zero_mem _)]
    exact zero_le

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
