import Foliation.Curves.LocalToGlobal.KummerCoverInertia

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

theorem monomial_exponents_nonneg_of_mem_Stil (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ c.lattice) [hreg : IsRegularLocalRing (S.chartInterKummer c M)]
    (hspan : Ideal.span {a : S.chartInterKummer c M | (∃ i, (a : E) = S.chartMonomialCoord c i) ∨ (∃ p, (a : E) = S.residueEvalInv (c.normalizedCoord p)) ∨
      ∃ i, (a : E) = S.scaledParam M i} = maximalIdeal (S.chartInterKummer c M))
    (hdim : ringKrullDim (S.chartInterKummer c M) = ((S.frame.valueRank + Fintype.card S.extendedTower.Index + S.dim : ℕ) : WithBot ℕ∞))
    {v : E} (hv : v ∈ S.chartInterKummer c M) (hv0 : v ≠ 0) (hvi : v⁻¹ ∈ S.chartInterKummer c M) (w : Fin S.frame.valueRank → ℤ)
    (hz : v * ∏ i, S.chartMonomialCoord c i ^ w i ∈ S.chartInterKummer c M) : ∀ i, 0 ≤ w i := by
  classical
  obtain ⟨hprime, hndvd⟩ := chartMonomialCoord_prime_and_not_dvd_in_Stil hS h1 h7 hc hM hspan hdim
  set y := stilRegularParams hS h1 h7 hc hM
  have hy : ∀ i, ((y (Sum.inl i) : S.chartInterKummer c M) : E) = S.chartMonomialCoord c i := fun i => rfl
  have hx0 : ∀ i, S.chartMonomialCoord c i ≠ 0 := fun i => LiftAlgebra.X_ne_zero h1 hS (hc.isBaseChart.exponent_mem i)
  intro i
  by_contra hneg
  push Not at hneg
  let wp : Fin S.frame.valueRank → ℕ := fun l => (w l).toNat
  let wm : Fin S.frame.valueRank → ℕ := fun l => (-w l).toNat
  have hsplit : ∀ l, S.chartMonomialCoord c l ^ w l * S.chartMonomialCoord c l ^ wm l = S.chartMonomialCoord c l ^ wp l := by
    intro l
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx0 l)]
    congr 1; simp only [wp, wm]; omega
  have hE : (v * ∏ l, S.chartMonomialCoord c l ^ w l) * ∏ l, S.chartMonomialCoord c l ^ wm l = v * ∏ l, S.chartMonomialCoord c l ^ wp l := by
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun l _ => hsplit l)
  have hvU : IsUnit (⟨v, hv⟩ : S.chartInterKummer c M) :=
    ⟨⟨⟨v, hv⟩, ⟨v⁻¹, hvi⟩, Subtype.ext (mul_inv_cancel₀ hv0), Subtype.ext (inv_mul_cancel₀ hv0)⟩, rfl⟩
  have hEq : (⟨v, hv⟩ : S.chartInterKummer c M) * ∏ l, y (Sum.inl l) ^ wp l =
      (⟨v * ∏ l, S.chartMonomialCoord c l ^ w l, hz⟩ : S.chartInterKummer c M) * ∏ l, y (Sum.inl l) ^ wm l := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, SubmonoidClass.coe_finsetProd, hy]
    exact hE.symm
  have hwm : wm i ≠ 0 := by simp only [wm]; omega
  have hdvd : y (Sum.inl i) ∣ (⟨v, hv⟩ : S.chartInterKummer c M) * ∏ l, y (Sum.inl l) ^ wp l := by
    rw [hEq]
    exact Dvd.dvd.mul_left ((dvd_pow_self _ hwm).trans
      (Finset.dvd_prod_of_mem (fun l => y (Sum.inl l) ^ wm l) (Finset.mem_univ i))) _
  rcases (hprime i).dvd_or_dvd hdvd with h | h
  · exact (hprime i).not_unit (isUnit_of_dvd_unit h hvU)
  · obtain ⟨l, -, hl⟩ := ((hprime i).dvd_finsetProd_iff _).1 h
    by_cases hwl : wp l = 0
    · rw [hwl, pow_zero] at hl; exact (hprime i).not_unit (isUnit_of_dvd_one hl)
    · have hil := (hprime i).dvd_of_dvd_pow hl
      by_cases hli : l = i
      · subst hli; simp only [wp] at hwl; omega
      · exact hndvd i l (Ne.symm hli) hil

theorem xpow_one_sub_sum_gam_mem_towerRingZero (hS : S.IsStandard) (h5 : BaseMonomialMembership S.residueField S.frame) {Ch : ExpansionChoices S} (hOK : Ch.IsValid)
    {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ} (hMB : S.ChartMeetsRequirements Ch Cq c s0 M γT) :
    S.frame.valuePow (1 - ∑ i, c.exponent i) ∈ c.stageRing 0 := by
  classical
  have hc : c.IsTowerChart := hMB.1
  have hEp := hMB.2.2.2.2.2.2.2
  have h1Q : (1 : ℝ) ∈ divisibleValueGroup S.residueField := lat_subset_divisibleValueGroup hc 1 hMB.2.2.2.2.2.2.1.2.2.2.2.2.2
  have hmon := h5 c.toBaseChart hc.isBaseChart
  have hgQ : ∀ i, c.exponent i ∈ divisibleValueGroup S.residueField := hc.isBaseChart.exponent_mem

  set e : Fin S.frame.valueRank → ℝ := fun j => |addValReal (S.frame.valueCoord j)| / Ch.monomialValuationBound with he
  have heQ : ∀ j, e j ∈ divisibleValueGroup S.residueField := fun j => abs_div_natCast_mem _ (valuation_frameCoord_mem_divisibleValueGroup hS j) _
  have he1 : ∀ j, e j ∈ AddSubmonoid.closure (Set.range c.exponent) := fun j =>
    ((hmon (e j) (heQ j)).1).1 (hEp _ (abs_valuation_frameCoord_div_mem_baseChartExponents j))
  have h1e : 1 - ∑ j, e j ∈ AddSubmonoid.closure (Set.range c.exponent) :=
    ((hmon _ ((divisibleValueGroup S.residueField).sub_mem h1Q (Submodule.sum_mem _ (fun j _ => heQ j)))).1).1 (hEp _ one_sub_sum_abs_valuation_div_mem_baseChartExponents)
  have h1N : (1 : ℝ) ∈ AddSubmonoid.closure (Set.range c.exponent) := by
    have := AddSubmonoid.add_mem _ h1e (AddSubmonoid.sum_mem _ (t := Finset.univ) (fun j _ => he1 j))
    rwa [sub_add_cancel] at this
  obtain ⟨m, hm⟩ := (AddSubmonoid.mem_closure_range_iff_of_fintype).1 h1N
  have hmi : ∀ i, 1 ≤ m i := by
    intro i
    have hN : 1 - c.exponent i ∈ AddSubmonoid.closure (Set.range c.exponent) :=
      ((hmon _ ((divisibleValueGroup S.residueField).sub_mem h1Q (hgQ i))).1).1 (xpow_one_sub_gam_mem_towerRingZero hS h5 hOK hMB i)
    obtain ⟨n, hn⟩ := (AddSubmonoid.mem_closure_range_iff_of_fintype).1 hN
    have hz : ∑ l, (((m l : ℤ) - n l - if l = i then 1 else 0) • c.exponent l) = 0 := by
      have e1 : ∑ l, (((m l : ℤ) - n l - if l = i then 1 else 0) • c.exponent l) =
          ∑ l, m l • c.exponent l - ∑ l, n l • c.exponent l - c.exponent i := by
        simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, natCast_zsmul]
      rw [e1, ← hm, ← hn]; ring
    have := Fintype.linearIndependent_iff.1 hc.isBaseChart.exponent_linearIndependent _ hz i
    simp only [if_true] at this
    omega
  have hrep : 1 - ∑ i, c.exponent i = ∑ l, (m l - 1) • c.exponent l := by
    have e2 : ∑ l, (m l - 1) • c.exponent l = ∑ l, m l • c.exponent l - ∑ l, c.exponent l := by
      rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← succ_nsmul, Nat.sub_add_cancel (hmi l)]
    rw [e2, ← hm]
  have hmem : 1 - ∑ i, c.exponent i ∈ AddSubmonoid.closure (Set.range c.exponent) := by
    rw [hrep]
    exact AddSubmonoid.sum_mem _ fun l _ => nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self l)) _
  exact ((hmon _ ((divisibleValueGroup S.residueField).sub_mem h1Q (Submodule.sum_mem _ fun i _ => hgQ i))).1).2 hmem

theorem idealGen_mem_prod_chartMonomialCoord_mul_Stil (hS : S.IsStandard) {Ch : ExpansionChoices S} (hOK : Ch.IsValid) (h1 : CoefficientFieldLifts S) (hL2 : ValuationRingPreimageHenselian S)
    (hL4 : ScaledHenselizationPassesDown S) (hD5 : ChartScaledHenselizationIsRegular S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (h5 : BaseMonomialMembership S.residueField S.frame) {Cq : Ω → ℝ}
    {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ} (hCM : S.IsScaleChoice Ch Cq c s0 M γT) (hMB : S.ChartMeetsRequirements Ch Cq c s0 M γT)
    (j : Fin Ch.numIdealGenerators) : ∃ cc ∈ S.chartInterKummer c (S.scaleExponent s0 M), Ch.idealGenerators j = (∏ i, S.chartMonomialCoord c i) * cc := by
  have hc : c.IsTowerChart := hMB.1
  have h1Q : (1 : ℝ) ∈ divisibleValueGroup S.residueField := lat_subset_divisibleValueGroup hc 1 hMB.2.2.2.2.2.2.1.2.2.2.2.2.2
  have h1L : (1 : ℝ) ∈ c.lattice := hMB.2.2.2.2.2.2.1.2.2.2.2.2.2
  have hgQ : ∀ i, c.exponent i ∈ divisibleValueGroup S.residueField := hc.isBaseChart.exponent_mem
  have hsQ : ∑ i, c.exponent i ∈ divisibleValueGroup S.residueField := Submodule.sum_mem _ fun i _ => hgQ i
  have hsL : ∑ i, c.exponent i ∈ c.lattice := AddSubgroup.sum_mem _ fun i _ => AddSubgroup.subset_closure (Set.mem_range_self i)
  have hX1 : S.liftedMonomial 1 = (∏ i, S.chartMonomialCoord c i) * S.liftedMonomial (1 - ∑ i, c.exponent i) := by
    rw [show (∏ i, S.chartMonomialCoord c i) = S.liftedMonomial (∑ i, c.exponent i) from (LiftAlgebra.X_sum h1 hS _ _ hgQ).symm,
      ← LiftAlgebra.X_add h1 hS hsQ ((divisibleValueGroup S.residueField).sub_mem h1Q hsQ), add_sub_cancel]
  have hX10 : S.liftedMonomial 1 ≠ 0 := LiftAlgebra.X_ne_zero h1 hS h1Q
  have hW : S.liftedMonomial (1 - ∑ i, c.exponent i) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := x_mem_henselRing_of_xpow_mem h1 hS h7 hc _ (xpow_one_sub_sum_gam_mem_towerRingZero hS h5 hOK hMB)
  have hβ := idealGen_div_X_mem_henselRing hS hOK h1 hL2 hL4 hD5 h7 hCM hMB j
  refine ⟨S.liftedMonomial (1 - ∑ i, c.exponent i) * (Ch.idealGenerators j / S.liftedMonomial 1), mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.2 ⟨Subalgebra.mul_mem _ hW hβ, ?_⟩, ?_⟩
  · exact mul_mem (x_mem_kummerExtension_of_mem_Lat hS h1 hc (sub_mem h1L hsL))
      (div_mem (mem_kummerExtension_of_mem_baseField c (hS.affineRing_le (hOK.idealGenerators_mem j))) (x_mem_kummerExtension_of_mem_Lat hS h1 hc h1L))
  · rw [← mul_assoc, ← hX1]; field_simp

theorem exists_valuation_on_Stil (hS : S.IsStandard) (hL2 : ValuationRingPreimageHenselian S) (hD5 : ChartScaledHenselizationIsRegular S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) :
    ∃ vt : E → ℝ, vt 1 = 1 ∧ (∀ a ∈ S.chartInterKummer c M, 0 ≤ vt a ∧ vt a ≤ 1) ∧
      (∀ a ∈ S.chartInterKummer c M, ∀ b ∈ S.chartInterKummer c M, vt (a * b) = vt a * vt b ∧ vt (a + b) ≤ max (vt a) (vt b)) ∧
      (∀ a ∈ S.chartInterKummer c M, Statement.CompleteModels.IsNonunitIn (S.chartInterKummer c M : Set E) a → vt a < 1) ∧
      ∀ a ∈ S.affineRing, vt a = ‖S.residueEval a‖ := by
  have hOsh := henselRing_le_Osh hS hL2 hD5 hc hM
  refine ⟨fun a => ‖S.residueEval a‖, by simp [ev_one_of_isStandard hS], fun a ha => ⟨norm_nonneg _, norm_ev_le_one_of_mem_henselRing hS hL2 hD5 hc hM ha.1⟩,
    fun a ha b hb => ⟨?_, ?_⟩, fun a ha hnu => ?_, fun a _ => rfl⟩
  · show ‖S.residueEval (a * b)‖ = ‖S.residueEval a‖ * ‖S.residueEval b‖
    rw [hS.residueEval_mul _ (hOsh ha.1) _ (hOsh hb.1), norm_mul]
  · show ‖S.residueEval (a + b)‖ ≤ max ‖S.residueEval a‖ ‖S.residueEval b‖
    rw [hS.residueEval_add _ (hOsh ha.1) _ (hOsh hb.1)]
    exact IsUltrametricDist.norm_add_le_max _ _
  · show ‖S.residueEval a‖ < 1
    by_contra hge
    rcases hnu with h0 | hni
    · rw [h0, ev_zero_of_isStandard hS, norm_zero] at hge; exact hge one_pos
    · obtain ⟨-, hai⟩ := inverse_mem_henselRing_of_norm_ev_eq_one hS hL2 hD5 hc hM ha.1 hge
      exact hni (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.2 ⟨hai, inv_mem (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 ha).2⟩)

end

end Foliation.Curves.LocalToGlobal
