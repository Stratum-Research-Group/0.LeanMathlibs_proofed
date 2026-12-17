import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.PolydiscLiftsAgreeingOnSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TeichmullerLiftOfUntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltFieldNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {n : ℕ} {S : Type u} [CommRing S]

theorem exists_untiltNorm_sub_le_of_isNear (V : PerfectCompleteValuation p O) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j j' : S →+* WittVector p O}
    (hd : IsDistinguished V (j' (C.definingEquation p)))
    (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j') :
    ∃ ϖ : O, V.v ϖ < 1 ∧ ∀ s, untiltNorm V (j' (C.definingEquation p)) (j' s - j s) ≤ V.v ϖ := by
  obtain ⟨ϖ, hϖ, hN⟩ := h
  refine ⟨ϖ, hϖ, fun s => ?_⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hN s)
  obtain ⟨c0, rfl⟩ := Ideal.Quotient.mk_surjective c
  have h0 : j' s - j s - c0 * WittVector.teichmuller p ϖ ∈ Ideal.span {j' (C.definingEquation p)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, map_mul]
    simp only [RingHom.comp_apply] at hc
    rw [hc]; ring
  obtain ⟨d, hd'⟩ := Ideal.mem_span_singleton'.1 h0
  refine ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd).2.2.2.1 _ ϖ).2 (Ideal.mem_span_pair.2 ⟨c0, d, ?_⟩)
  rw [hd']; ring

theorem v_constantCoeff_sub_lt_one_of_isNear (V : PerfectCompleteValuation p O) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j j' : S →+* WittVector p O}
    (hd : IsDistinguished V (j' (C.definingEquation p)))
    (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j') (s : S) : V.v (WittVector.constantCoeff (j' s - j s)) < 1 := by
  obtain ⟨ϖ, hϖ, hle⟩ := exists_untiltNorm_sub_le_of_isNear V hd h
  have h1 : untiltNorm V (j' (C.definingEquation p)) (j' s - j s) < 1 := lt_of_le_of_lt (hle s) hϖ
  exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftNorm.untiltNorm_lt_one_iff hd _).1 h1

theorem untiltNorm_logFactor_pos (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    (j : S →+* WittVector p O)
    (τ₀ : Fin n → O) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) (i : Fin n) : 0 < untiltNorm V ξ (j (C.logFactor i)) := by
  obtain ⟨hT, hmul, -, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor
  split_ifs with hi
  · obtain ⟨w, hw, he⟩ := hL.1 i hi
    rw [he, hmul, hT, hunit w hw, mul_one]
    have hne : τ₀ i ≠ 0 := by
      intro h0; apply hL.2.1
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [h0]; exact zero_pow (by have := C.α_pos i hi; omega)
    exact pos_iff_ne_zero.2 (fun h => hne (V.eq_zero _ h))
  · rw [map_one, hunit 1 isUnit_one]; exact zero_lt_one

theorem untiltNorm_pow (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (y : WittVector p O) (k : ℕ) :
    untiltNorm V ξ (y ^ k) = untiltNorm V ξ y ^ k := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  induction k with
  | zero => simpa using hN.2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  | succ k ih => rw [pow_succ, hN.2.1, ih, pow_succ]
end

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [CommRing kb] [Field Kb]
  [Algebra kb Kb] {m : ℕ} {t : Fin m → Λ}

theorem mem_boundaryTube_of_isChartLift (V : PerfectCompleteValuation p O) (hB : ChartAxioms Λ) (hVa : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hPF : ValuativePointProperties Λ)
    {jj : ℕ} (T : TiltPairWithChartBasis V Λ K kb Kb t jj) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch)
    {P : UntiltPoint V Λ K t} {j : D.S →+* WittVector p O} (h : D.IsChartLift V P j) (hR : P.R ∈ spec D.R)
    {w : LocalSeminorm Λ K}
    (hw : P.LiesOver w) : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F (spec D.R) := by
  obtain ⟨-, hAX, hg⟩ := T.chR D hD
  have hpi := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_uniformizer_of_isChartLift V D P j h
  refine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.mem_boundaryTube_of_v_lt_one hB hVa hI hPF T.F D.R _ hAX hg (D.πR).2 w (by rw [hw.1]; exact hR) ?_ ?_ ?_
  · intro f hf; rw [hw.2]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_le_one_of_isChartLift V D P j h ⟨f, hf⟩
  · rw [hw.2, hpi.1]; exact hpi.2.1
  · rw [hw.2, hpi.1]; exact hpi.2.2

theorem mem_boundaryTube_of_isNear (V : PerfectCompleteValuation p O) (hB : ChartAxioms Λ) (hVa : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hPF : ValuativePointProperties Λ)
    {jj : ℕ} (T : TiltPairWithChartBasis V Λ K kb Kb t jj) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch)
    {O' : PointSpace Λ K} (hO' : IsOpenSubspace O' T.F.X) {P Q : UntiltPoint V Λ K t} {j j' : D.S →+* WittVector p O}
    (hP : D.IsChartLift V P j) (hQ : D.IsChartLift V Q j') (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V D.C j j') (hQR : Q.R ∈ spec D.R)
    {w w' : LocalSeminorm Λ K} (hPw : P.LiesOver w) (hQw : Q.LiesOver w') (hwt : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F O') :
    w' ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F O' := by
  obtain ⟨-, -, R, ⟨hRO, hRb⟩, hc⟩ := hwt
  have hle : D.R ≤ w.R := fun f hf => by rw [hPw.1]; exact hP.1 ⟨f, hf⟩
  have h1 : ∀ f ∈ D.R, w.v f ≤ 1 := fun f hf => by
    rw [hPw.2]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_le_one_of_isChartLift V D P j hP ⟨f, hf⟩
  obtain ⟨R1, hR1, hc1⟩ := hPF.cen_ex hle h1
  have hRR : R = R1 := hPF.cen_uniq T.F.var (hO'.1 hRO) ((T.chR D hD).2.1 hR1) hc hc1
  rw [← hRR] at hR1
  obtain ⟨hw'X, hπ', -⟩ := mem_boundaryTube_of_isChartLift V hB hVa hI hPF T hD hQ hQR hQw
  have hc' : w'.IsCentredAt R := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.TiltPolydiscConstOfUntiltPolydiscConst.isCentredAt_of_lt_one_iff (hB.spec_iff.1 hR1).2 hc
    (fun y hy => by rw [hQw.1]; exact hQ.1 ⟨y, hy⟩)
    (fun a ha => by rw [hQw.2]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_le_one_of_isChartLift V D Q j' hQ ⟨a, ha⟩)
    (fun a ha => by rw [hPw.2, hQw.2]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.TiltPolydiscConstOfUntiltPolydiscConst.seminorm_lt_one_iff_of_isNear V D hP hQ hsc ⟨a, ha⟩)
  exact ⟨hw'X, hπ', R, ⟨hRO, hRb⟩, hc'⟩

theorem seminorm_pos_of_unit_mul_monomial (V : PerfectCompleteValuation p O) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} {Q : UntiltPoint V Λ K t}
    {j' : D.S →+* WittVector p O}
    (hQ : D.IsChartLift V Q j') {w : LocalSeminorm Λ K} (hQw : Q.LiesOver w) {r₀ : ℕ} (hr : 0 < r₀) {x : Fin D.n → D.R}
    {γ : Fin D.n → ℕ} (hx : ∀ l, D.ι (x l) = Ideal.Quotient.mk _ (D.C.coord l)) (hα : ∀ l, D.C.α l = r₀ * γ l)
    {Th : K} (hTh : ∃ u : D.R, IsUnit u ∧ Th = (u : K) * ∏ l, ((x l : D.R) : K) ^ γ l) : 0 < Q.seminorm Th := by
  obtain ⟨u, hu, rfl⟩ := hTh
  have hd : IsDistinguished V (j' (D.C.definingEquation p)) := hQ.2.2.1
  have hmem : ∀ y : D.R, (y : K) ∈ w.R := fun y => by rw [hQw.1]; exact hQ.1 y
  have hs : Ideal.Quotient.mk (Ideal.span {D.C.definingEquation p}) (∏ l, D.C.coord l ^ γ l) = D.ι (∏ l, x l ^ γ l) := by
    simp only [map_prod, map_pow, hx]
  have hv := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_eq_untiltNorm_of_isChartLift V D Q j' hQ (∏ l, x l ^ γ l) _ hs
  have hpi := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_uniformizer_of_isChartLift V D Q j' hQ).2.1
  have hpow : j' (∏ i, D.C.coord i ^ D.C.α i) = (j' (∏ l, D.C.coord l ^ γ l)) ^ r₀ := by
    simp only [map_prod, map_pow, hα]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm]
  rw [hpow, untiltNorm_pow V hd, NNReal.coe_pow] at hpi
  have hxg : 0 < (untiltNorm V (j' (D.C.definingEquation p)) (j' (∏ l, D.C.coord l ^ γ l)) : ℝ) :=
    lt_of_pow_lt_pow_left₀ r₀ (NNReal.coe_nonneg _) (by rwa [zero_pow (by omega)])
  have e : (∏ l, ((x l : D.R) : K) ^ γ l) = ((∏ l, x l ^ γ l : D.R) : K) := by push_cast; rfl
  obtain ⟨uu, rfl⟩ := hu
  have hinv : ((uu : D.R) : K) * (((uu⁻¹ : D.Rˣ) : D.R) : K) = 1 := by
    rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]
  have hu1 : w.v ((uu : D.R) : K) * w.v (((uu⁻¹ : D.Rˣ) : D.R) : K) = 1 := by
    rw [← w.mul _ (hmem _) _ (hmem _), hinv, w.one]
  have hu0 : 0 < w.v ((uu : D.R) : K) := by
    refine lt_of_le_of_ne (w.nonneg _) fun h0 => ?_
    rw [← h0, zero_mul] at hu1; exact zero_ne_one hu1
  rw [← hQw.2, e, w.mul _ (hmem _) _ (hmem _), hQw.2 ((∏ l, x l ^ γ l : D.R) : K), hv]
  exact mul_pos hu0 hxg

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltFieldNorm
