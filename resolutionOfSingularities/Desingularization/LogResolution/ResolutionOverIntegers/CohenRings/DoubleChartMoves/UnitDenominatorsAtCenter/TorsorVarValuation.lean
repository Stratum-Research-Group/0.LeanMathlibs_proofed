import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ZeroSectionNeighborhoodDescent
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.PointExtensionOnCharts

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem v_eq_one_of_isUnit (Vp : PerfectCompleteValuation p O) {u : O} (hu : IsUnit u) : Vp.v u = 1 := by
  obtain ⟨w, rfl⟩ := hu
  apply le_antisymm (Vp.le_one _)
  have h1 : Vp.v (w : O) * Vp.v ((w⁻¹ : Oˣ) : O) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  calc (1 : NNReal) = Vp.v (w : O) * Vp.v ((w⁻¹ : Oˣ) : O) := h1.symm
    _ ≤ Vp.v (w : O) * 1 := by gcongr; exact Vp.le_one _
    _ = Vp.v (w : O) := mul_one _

theorem v_lt_one_of_mem_span (Vp : PerfectCompleteValuation p O) {ϖ m : O} (hϖ : Vp.v ϖ < 1) (hm : m ∈ Ideal.span {ϖ}) : Vp.v m < 1 := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hm
  rw [map_mul]
  calc Vp.v a * Vp.v ϖ ≤ 1 * Vp.v ϖ := by gcongr; exact Vp.le_one _
    _ = Vp.v ϖ := one_mul _
    _ < 1 := hϖ

theorem v_eq_one_of_v_sub_lt_one (Vp : PerfectCompleteValuation p O) {a b : O} (ha : Vp.v a = 1) (h : Vp.v (a - b) < 1) : Vp.v b = 1 := by
  have e : b = a - (a - b) := by ring
  rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [ha]; exact h), ha]

theorem v_left_eq_one_of_v_mul_eq_one (Vp : PerfectCompleteValuation p O) {a b : O} (h : Vp.v (a * b) = 1) : Vp.v a = 1 := by
  apply le_antisymm (Vp.le_one _)
  rw [map_mul] at h
  calc (1 : NNReal) = Vp.v a * Vp.v b := h.symm
    _ ≤ Vp.v a * 1 := by gcongr; exact Vp.le_one _
    _ = Vp.v a := mul_one _

theorem v_map_eq_one_of_isUnit_mk (Vp : PerfectCompleteValuation p O) {C : Type u} [CommRing C] (f : C) (φ : C →+* O) (hf : Vp.v (φ f) < 1)
    (c : C) (hc : IsUnit (Ideal.Quotient.mk (Ideal.span {f}) c)) : Vp.v (φ c) = 1 := by
  obtain ⟨u, hu⟩ := hc.exists_right_inv
  obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {f})), Ideal.Quotient.eq] at hu
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hu
  have hm : 1 - φ c * φ c' ∈ Ideal.span {φ f} :=
    Ideal.mem_span_singleton'.mpr ⟨-φ a, by rw [neg_mul, ← map_mul, ha]; simp⟩
  exact v_left_eq_one_of_v_mul_eq_one Vp (b := φ c') (v_eq_one_of_v_sub_lt_one Vp (map_one _) (v_lt_one_of_mem_span Vp hf hm))

theorem v_eq_of_eq_teichmuller_mul_unit (Vp : PerfectCompleteValuation p O) {l ξi τi : O} {w J : WittVector p O} (hw : IsUnit w)
    (hj : J = WittVector.teichmuller p τi * w) (hl : l * WittVector.constantCoeff J = ξi) (hv : Vp.v l = 1) :
    Vp.v ξi = Vp.v τi := by
  rw [← hl, hj, map_mul, map_mul, map_mul, hv, one_mul, v_eq_one_of_isUnit Vp (hw.map WittVector.constantCoeff), mul_one,
    WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]

theorem prod_pow_eq_of_equiv {n r : ℕ} (xs : Finset (Fin n)) (I : Finset (Fin r)) (e : {i // i ∈ xs} ≃ {k // k ∈ I})
    (a : Fin n → ℕ) (ha0 : ∀ i ∉ xs, a i = 0) (ξ : Fin n → O) (y : Fin r → O) (A : Fin r → ℕ)
    (h : ∀ i (hi : i ∈ xs), ξ i = y (e ⟨i, hi⟩).1 ∧ a i = A (e ⟨i, hi⟩).1) :
    ∏ i, ξ i ^ a i = ∏ k ∈ I, y k ^ A k := by
  rw [← Finset.prod_subset (Finset.subset_univ xs) (fun i _ hi => by rw [ha0 i hi, pow_zero]),
    ← Finset.prod_coe_sort xs, ← Finset.prod_coe_sort I]
  refine Fintype.prod_equiv e _ _ (fun i => ?_)
  obtain ⟨h1, h2⟩ := h i.1 i.2
  rw [h1, h2]

theorem span_prod_pow_eq_of_isUnit {r : ℕ} (I : Finset (Fin r)) (y : Fin r → O) (A : Fin r → ℕ) (hu : ∀ k ∉ I, IsUnit (y k)) :
    Ideal.span {∏ k ∈ I, y k ^ A k} = Ideal.span {∏ k, y k ^ A k} := by
  rw [← Finset.prod_mul_prod_compl I, Ideal.span_singleton_mul_right_unit]
  exact Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one
    (fun k hk => (hu k (Finset.mem_compl.mp hk)).pow _)

theorem torsorVar_isUnit {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n)) (r' : ℕ)
    (v : ↥J ⊕ Fin r') : IsUnit (torsorVar p C J r' v) := by
  have hd : (MvPolynomial.X v : MvPolynomial (↥J ⊕ Fin r') (QuotientPMonomial p C)) ∣ torsorDenominator p C J r' := by
    rcases v with i | e
    · exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
    · exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ e)) _
  exact isUnit_of_dvd_unit (map_dvd (algebraMap _ (TorsorAlgebra p C J r')) hd) (IsLocalization.Away.algebraMap_isUnit _)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.PointExtensionOnCharts
