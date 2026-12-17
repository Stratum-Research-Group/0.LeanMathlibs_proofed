import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.PolydiscConstancyPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltPointOfLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ConstantCoeffTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartRestrictionCenters
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.TiltPolydiscConstOfUntiltPolydiscConst
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem toFun_div_of_toFun_eq_one (w : LocalSeminorm k K) {a b : K} (ha : a ∈ w.R) (hb : b ∈ w.R) (hb0 : b ≠ 0) (hbi : b⁻¹ ∈ w.R)
    (h1 : w.v b = 1) : w.v (a / b) = w.v a := by
  have e : w.v (b * b⁻¹) = w.v b * w.v b⁻¹ := w.mul _ hb _ hbi
  rw [mul_inv_cancel₀ hb0, w.one, h1, one_mul] at e
  rw [div_eq_mul_inv, w.mul _ ha _ hbi, ← e, mul_one]

theorem isCentredAt_of_lt_one_iff {Ar R : Subalgebra k K} (hR : IsLocalizationOf Ar R) {w w' : LocalSeminorm k K} (hc : w.IsCentredAt R)
    (hA' : Ar ≤ w'.R) (hle' : ∀ a ∈ Ar, w'.v a ≤ 1) (hiff : ∀ a ∈ Ar, w.v a < 1 ↔ w'.v a < 1) :
    w'.IsCentredAt R := by
  obtain ⟨hAR, hfr⟩ := hR
  have hw1 : ∀ b ∈ Ar, IsUnitIn R b → w.v b = 1 := fun b hb hbU =>
    le_antisymm (hc.2 b (hAR hb)).1 (not_lt.1 fun h => ((hc.2 b (hAR hb)).2.1 h) hbU)
  have hb : ∀ b ∈ Ar, IsUnitIn R b → b⁻¹ ∈ w'.R ∧ w'.v b = 1 := by
    intro b hb hbU
    have h1 : w'.v b = 1 := le_antisymm (hle' b hb)
      (not_lt.1 fun h => (not_lt.2 (hw1 b hb hbU).ge) ((hiff b hb).2 h))
    have hU : IsUnitIn w'.R b := by
      by_contra hn
      have := (w'.supp b (hA' hb)).2 hn
      rw [h1] at this
      exact one_ne_zero this
    exact ⟨hU.2.2, h1⟩
  have hval : ∀ a ∈ Ar, ∀ b ∈ Ar, IsUnitIn R b →
      (a / b ∈ w'.R ∧ w'.v (a / b) = w'.v a) ∧ w.v (a / b) = w.v a := by
    intro a ha b hb' hbU
    obtain ⟨hbi, h1⟩ := hb b hb' hbU
    refine ⟨⟨?_, toFun_div_of_toFun_eq_one w' (hA' ha) (hA' hb') hbU.2.1 hbi h1⟩, ?_⟩
    · rw [div_eq_mul_inv]
      exact w'.R.mul_mem (hA' ha) hbi
    · exact toFun_div_of_toFun_eq_one w (hc.1 (hAR ha)) (hc.1 (hAR hb')) hbU.2.1 (hc.1 hbU.2.2) (hw1 b hb' hbU)
  refine ⟨fun x hx => ?_, fun f hf => ?_⟩
  · obtain ⟨a, ha, b, hb', hbU, rfl⟩ := hfr x hx
    exact (hval a ha b hb' hbU).1.1
  · have hcf := hc.2 f hf
    obtain ⟨a, ha, b, hb', hbU, rfl⟩ := hfr f hf
    obtain ⟨⟨-, e'⟩, e⟩ := hval a ha b hb' hbU
    rw [e']
    rw [e] at hcf
    exact ⟨hle' a ha, (hiff a ha).symm.trans hcf.2⟩
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable {m : ℕ} {t : Fin m → Λ}

theorem v_constantCoeff_lt_one (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) :
    V.v (WittVector.constantCoeff ξ) < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  rw [map_add, map_mul, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, map_natCast,
    CharP.cast_eq_zero, zero_mul, add_zero]
  exact ha

theorem seminorm_lt_one_iff_of_isNear (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) {P Q : UntiltPoint V Λ K t}
    {j j' : D.S →+* WittVector p O}
    (hP : D.IsChartLift V P j) (hQ : D.IsChartLift V Q j') (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V D.C j j') (x : D.R) :
    P.seminorm (x : K) < 1 ↔ Q.seminorm (x : K) < 1 := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι x)
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_eq_untiltNorm_of_isChartLift V D P j hP x s hs, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_eq_untiltNorm_of_isChartLift V D Q j' hQ x s hs,
    NNReal.coe_lt_one, NNReal.coe_lt_one, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftNorm.untiltNorm_lt_one_iff hP.2.2.1,
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftNorm.untiltNorm_lt_one_iff hQ.2.2.1]
  obtain ⟨ϖ, hϖ, hN⟩ := hsc
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hN s)
  obtain ⟨c0, rfl⟩ := Ideal.Quotient.mk_surjective c
  have h0 : j' s - j s - c0 * WittVector.teichmuller p ϖ ∈ Ideal.span {j' (D.C.definingEquation p)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, map_mul]
    simp only [RingHom.comp_apply] at hc
    rw [hc]
    ring
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 h0
  have hδ : V.v (WittVector.constantCoeff (j' s) - WittVector.constantCoeff (j s)) < 1 := by
    have e : WittVector.constantCoeff (j' s) - WittVector.constantCoeff (j s) =
        WittVector.constantCoeff c0 * ϖ +
          WittVector.constantCoeff d * WittVector.constantCoeff (j' (D.C.definingEquation p)) := by
      have := congrArg WittVector.constantCoeff hd
      rw [map_mul, map_sub, map_sub, map_mul, WittVector.constantCoeff_apply (WittVector.teichmuller p ϖ),
        WittVector.teichmuller_coeff_zero] at this
      rw [this]
      ring
    rw [e]
    refine lt_of_le_of_lt (V.v.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one _)) hϖ
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one _)) (v_constantCoeff_lt_one V hQ.2.2.1)
  rw [← WittVector.constantCoeff_apply, ← WittVector.constantCoeff_apply]
  constructor
  · intro h
    have e : WittVector.constantCoeff (j' s) =
        (WittVector.constantCoeff (j' s) - WittVector.constantCoeff (j s)) +
          WittVector.constantCoeff (j s) := by ring
    rw [e]
    exact lt_of_le_of_lt (V.v.map_add _ _) (max_lt hδ h)
  · intro h
    have e : WittVector.constantCoeff (j s) =
        WittVector.constantCoeff (j' s) -
          (WittVector.constantCoeff (j' s) - WittVector.constantCoeff (j s)) := by ring
    rw [e]
    exact lt_of_le_of_lt (V.v.map_sub _ _) (max_lt h hδ)

theorem exists_isChartLift_liesOver_boundaryTube (V : PerfectCompleteValuation p O) [FaithfulSMul Λ K] (hB : ChartAxioms Λ) (hVa : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hPF : ValuativePointProperties Λ)
    {jj : ℕ} (T : TiltPairWithChartBasis V Λ K kb Kb t jj) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb}
    (hD : D ∈ T.ch) {P : UntiltPoint V Λ K t} {j : D.S →+* WittVector p O} (h : D.IsChartLift V P j) :
    ∃ (P' : UntiltPoint V Λ K t) (w : LocalSeminorm Λ K), D.IsChartLift V P' j ∧ P'.LiesOver w ∧
      w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F (spec D.R) := by
  obtain ⟨-, hAX, hg⟩ := T.chR D hD
  obtain ⟨P', h', hspec⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_isChartLift_support_mem_spec V D P j h
  obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm Λ t K p O V (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) P'
  have hpi := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_uniformizer_of_isChartLift V D P' j h'
  refine ⟨P', w, h', hw, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.mem_boundaryTube_of_v_lt_one hB hVa hI hPF T.F D.R _ hAX hg (D.πR).2 w
    (by rw [hw.1]; exact hspec) ?_ ?_ ?_⟩
  · intro f hf
    rw [hw.2]
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_le_one_of_isChartLift V D P' j h' ⟨f, hf⟩
  · rw [hw.2, hpi.1]
    exact hpi.2.1
  · rw [hw.2, hpi.1]
    exact hpi.2.2

end
section
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift (le_localizationAt)
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {m : ℕ} {t : Fin m → Λ}

theorem exists_untiltPoint_isTeichmullerLift (V : PerfectCompleteValuation p O) [IsLocalRing Λ] {κ : Type u} [Field κ] [CharP κ p] {Kκ : Type u} [Field Kκ]
    [Algebra κ Kκ] {red : Λ →+* κ} {e : ℕ} {s : Fin e → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ)
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kκ) (τP : TiltPoint V κ Kκ) (τ : D.S →+* O) (h : D.IsChartForm V τP τ) :
    ∃ (P : UntiltPoint V Λ K t) (j : D.S →+* WittVector p O), D.IsChartLift V P j ∧ Corresponds V D.C j τ ∧
      IsTeichmullerLift D.C τ j := by
  obtain ⟨_hR, htilt, _hη⟩ := h
  obtain ⟨j, hj, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsUniqueTeichmullerLift (p := p) (O := O) D.n D.S D.C τ
  obtain ⟨hL, hD⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.teichmullerLiftIsChartLift V D.n D.S D.C τ j htilt hj
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hC : UntiltFieldIsValued V := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V
  obtain ⟨hnO, hdom, hmulC, -, -, halg, -⟩ := hC _ hD
  have : IsDomain (UntiltRing V (j (D.C.definingEquation p))) := hdom
  obtain ⟨hT, hmul, -, -, -, h1, -, -, -, -, -⟩ := hN _ hD
  have hΛ : ∀ c : Λ, localizedResidueMap V D j (algebraMap Λ (localizedSupport V D j) c) =
      algebraMap _ (UntiltField V (j (D.C.definingEquation p))) (residueMap V D j (algebraMap Λ D.R c)) := fun c => by
    have h1 : (algebraMap Λ (localizedSupport V D j) c) =
        ⟨algebraMap Λ D.R c, le_localizationAt _ _ (algebraMap Λ D.R c).2⟩ := rfl
    rw [h1, localizedResidueMap_coe]
  have hnorm1 : ∀ x : UntiltRing V (j (D.C.definingEquation p)), untiltRingNorm V (j (D.C.definingEquation p)) x ≤ 1 := fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hnO]
    exact h1 y
  have hπ : untiltRingNorm V (j (D.C.definingEquation p)) (residueMap V D j D.πR) < 1 := by
    have e : residueMap V D j D.πR = Ideal.Quotient.mk _ (j D.C.monomial) := by
      simp only [residueMap, RingHom.comp_apply, D.hπ, inducedQuotientMap_mk]
    obtain ⟨W, hW⟩ := exists_map_monomial_eq_teichmuller_mul_of_isLift V D.C j _ hL
    rw [e, hnO, hW, hmul, hT]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (h1 W)) hL.2.2
  let P : UntiltPoint V Λ K t :=
    { ξ := j (D.C.definingEquation p)
      dist := hD
      R := localizedSupport V D j
      η := localizedResidueMap V D j
      ker := localizedResidueMap_eq_zero_iff V D j
      adm := fun i => by
        rw [hΛ, halg]
        have hnu : ¬ IsUnit (t i) := by
          have hm : t i ∈ IsLocalRing.maximalIdeal Λ := by
            rw [hB.maxl]
            exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
          exact mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal _).1 hm)
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (D.algebraMap_mem_span_uniformizer_of_not_isUnit (t i) hnu)
        rw [← hr, map_mul, ← halg, map_mul, hmulC, halg, halg]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (hnorm1 _)) hπ
      bdd := fun c => by rw [hΛ, halg]; exact hnorm1 _ }
  have hP : D.IsChartLift V P j := by
    refine ⟨fun x => le_localizationAt _ _ x.2, ⟨_, hL⟩, hD, rfl, ?_⟩
    intro x s hs
    show localizedResidueMap V D j ⟨x, le_localizationAt _ _ x.2⟩ = _
    rw [localizedResidueMap_coe]
    simp only [residueMap, RingHom.comp_apply, ← hs, inducedQuotientMap_mk]
    rfl
  have hx : j (∏ i, D.C.coord i ^ D.C.α i) = WittVector.teichmuller p (boundaryMonomialAt D.C τ) := by
    simp only [boundaryMonomialAt, map_prod, map_pow, hj.2]
  have hFF : j (D.C.definingEquation p) = (p : WittVector p O) - j (∏ i, D.C.coord i ^ D.C.α i) * j D.C.g := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation, map_sub, map_mul, map_natCast]
    rfl
  have hp : (p : WittVector p O) = j (D.C.definingEquation p) + WittVector.teichmuller p (boundaryMonomialAt D.C τ) * j D.C.g := by
    rw [hFF, hx]
    ring
  refine ⟨P, j, hP, ⟨htilt, fun i _ => ?_, fun s => ?_⟩, hj⟩
  · rw [hj.2 i, sub_self, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.untiltNorm_zero]
    exact zero_le
  · have hcc : WittVector.constantCoeff (j s - WittVector.teichmuller p (τ s)) = 0 := by
      rw [map_sub, ← RingHom.comp_apply WittVector.constantCoeff j, hj.1, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self]
    obtain ⟨y, hy⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift.exists_eq_prime_mul_of_constantCoeff_eq_zero _ hcc
    rw [hy, hp]
    exact Ideal.mul_mem_right _ _ (Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))))
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.TiltPolydiscConstOfUntiltPolydiscConst
