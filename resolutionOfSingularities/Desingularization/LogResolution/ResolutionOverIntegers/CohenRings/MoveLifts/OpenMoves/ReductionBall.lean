import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NearIffReductionEq
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace ReductionBallValuation

theorem v_le_of_dvd (Vp : PerfectCompleteValuation p O) {a b : O} (h : a ∣ b) : Vp.v b ≤ Vp.v a := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul]
  exact mul_le_of_le_one_right (by positivity) (Vp.le_one c)

theorem isUnit_of_v_eq_one (Vp : PerfectCompleteValuation p O) {a : O} (h : Vp.v a = 1) : IsUnit a :=
  isUnit_of_dvd_one (Vp.dvd_of_le 1 a (by rw [h, map_one]))

theorem v_eq_one_of_isUnit (Vp : PerfectCompleteValuation p O) {a : O} (h : IsUnit a) : Vp.v a = 1 := by
  obtain ⟨b, hb⟩ := h.exists_right_inv
  have h1 := congrArg Vp.v hb
  rw [map_mul, map_one] at h1
  apply le_antisymm (Vp.le_one a)
  calc (1 : NNReal) = Vp.v a * Vp.v b := h1.symm
    _ ≤ Vp.v a * 1 := mul_le_mul_of_nonneg_left (Vp.le_one b) (by positivity)
    _ = Vp.v a := mul_one _

theorem v_constantCoeff_coord_eq (Vp : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S}
    {j : S →+* WittVector p O} {τ₀ : Fin n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j τ₀) (i : Fin n) (hi : i ∈ C.xs) :
    Vp.v (WittVector.constantCoeff (j (C.coord i))) = Vp.v (τ₀ i) := by
  obtain ⟨w, hw, he⟩ := hL.1 i hi
  rw [he, map_mul, map_mul]
  have h1 : WittVector.constantCoeff (WittVector.teichmuller p (τ₀ i)) = τ₀ i := by
    simp [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  rw [h1, v_eq_one_of_isUnit Vp (hw.map WittVector.constantCoeff), mul_one]

theorem v_admissibleMonomial_eq (Vp : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S}
    {τ₀ ξ : Fin n → O} (hA : IsAdmissible Vp C τ₀ ξ) : Vp.v (admissibleMonomial C ξ) = Vp.v (∏ i, τ₀ i ^ C.α i) := by
  unfold admissibleMonomial
  simp only [map_prod, map_pow]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ C.xs
  · rw [hA i hi]
  · rw [C.α_zero i hi, pow_zero, pow_zero]

theorem sub_mem_span_of_congMod {E : Type*} [CommRing E] {ϖ ϖ'' : O} {ρ ρ' : E →+* O ⧸ Ideal.span {ϖ}}
    (hc : CongMod ϖ'' ρ ρ') (hd : ϖ'' ∣ ϖ) {e : E} {a a' : O} (ha : ρ e = Ideal.Quotient.mk _ a)
    (ha' : ρ' e = Ideal.Quotient.mk _ a') : a - a' ∈ Ideal.span {ϖ''} := by
  obtain ⟨y, hy, hy2⟩ := hc e
  rw [ha, ha', ← map_sub] at hy
  have h1 : a - a' - y ∈ Ideal.span {ϖ} := Ideal.Quotient.eq.mp hy.symm
  have hle : Ideal.span {ϖ} ≤ Ideal.span {ϖ''} := Ideal.span_singleton_le_span_singleton.mpr hd
  have := Ideal.add_mem _ (hle h1) hy2
  simpa using this

theorem exists_mem_span_of_forall_v_le_lt_one (Vp : PerfectCompleteValuation p O) {E : Type*} {ϖ : O} (f : E → O ⧸ Ideal.span {ϖ}) (r : NNReal) (hr : r < 1)
    (h : ∀ e, ∃ y : O, Ideal.Quotient.mk _ y = f e ∧ Vp.v y ≤ r) :
    ∃ ϖ' : O, Vp.v ϖ' < 1 ∧ ∀ e, f e ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {ϖ}) ϖ'} := by
  obtain ⟨ϖ', hϖ⟩ := Vp.exists_val (max r (1 / 2)) (lt_max_of_lt_right (by norm_num)) (max_le hr.le (by norm_num))
  refine ⟨ϖ', by rw [hϖ]; exact max_lt hr (by norm_num), fun e => ?_⟩
  obtain ⟨y, hy, hv⟩ := h e
  obtain ⟨c, rfl⟩ := Vp.dvd_of_le y ϖ' (by rw [hϖ]; exact hv.trans (le_max_left _ _))
  rw [← hy, map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

end ReductionBallValuation

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ReductionBallValuation in
theorem nearOfReductionCongMod (Vp : PerfectCompleteValuation p O) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.NearOfReductionCongMod Vp := by
  intro n S _ C J r' j j' τ₀ τ₀' ξ ξe ϖ'' ρ ρ' hAC _hJ hL hL' hA hA' hout hR hR' hdvd hϖ1 hc
  have hπ : Vp.v (∏ i, τ₀ i ^ C.α i) ≤ Vp.v ϖ'' := by
    rw [← v_admissibleMonomial_eq Vp hA]; exact v_le_of_dvd Vp hdvd
  have key := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.nearIffReductionEq Vp n S hAC C j j' τ₀ τ₀' ξ ϖ'' hL hL' hA hπ hϖ1
  have hS : ∀ s, WittVector.constantCoeff (j' s) - WittVector.constantCoeff (j s) ∈ Ideal.span {ϖ''} := by
    intro s
    have h := sub_mem_span_of_congMod hc hdvd (hR.1 s) (hR'.1 s)
    have h2 := (Ideal.span {ϖ''}).neg_mem h
    simpa using h2
  refine key.mpr ⟨hA', hS, ?_⟩
  intro i hi
  by_cases hiJ : i ∈ J
  · obtain ⟨l, hl, hρl⟩ := hR.2.1 ⟨i, hiJ⟩
    obtain ⟨l', hl', hρl'⟩ := hR'.2.1 ⟨i, hiJ⟩
    have hd := sub_mem_span_of_congMod hc hdvd hρl hρl'
    obtain ⟨c, hcq⟩ := Ideal.mem_span_singleton'.mp hd
    set a := WittVector.constantCoeff (j (C.coord i)) with ha_def
    set a' := WittVector.constantCoeff (j' (C.coord i)) with ha'_def
    have hl0 : l * a = ξ i := hl
    have hl0' : l' * a' = ξ i := hl'
    have hva' : Vp.v a' = Vp.v (ξ i) := by rw [v_constantCoeff_coord_eq Vp hL' i hi, hA' i hi]
    have hne : τ₀ i ≠ 0 := by
      intro h0
      apply hL.2.1
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [h0]
      exact zero_pow (by have := C.α_pos i hi; omega)
    have hvne : Vp.v a' ≠ 0 := by
      rw [hva', hA i hi]; exact fun h => hne (Vp.eq_zero _ h)
    have hvl' : Vp.v l' = 1 := by
      have h1 := congrArg Vp.v hl0'
      rw [map_mul, ← hva'] at h1
      exact mul_right_cancel₀ hvne (h1.trans (one_mul _).symm)
    obtain ⟨u, hu⟩ := (isUnit_of_v_eq_one Vp hvl').exists_left_inv
    refine Ideal.mem_span_singleton'.mpr ⟨u * c, ?_⟩
    calc u * c * (ϖ'' * a) = u * ((l - l') * a) := by rw [← hcq]; ring
      _ = u * (l' * a' - l' * a) := by rw [sub_mul, hl0, ← hl0']
      _ = (u * l') * (a' - a) := by ring
      _ = a' - a := by rw [hu, one_mul]
  · have hv1 : Vp.v (ξ i) = 1 := hout i hi hiJ
    have hua : IsUnit (WittVector.constantCoeff (j (C.coord i))) :=
      isUnit_of_v_eq_one Vp (by rw [v_constantCoeff_coord_eq Vp hL i hi, ← hA i hi, hv1])
    rw [Ideal.span_singleton_mul_right_unit hua]
    exact hS (C.coord i)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
