import Foliation.Curves.LocalToGlobal.MonomialDenominators

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

def HasMonomialDenominator (St : Subalgebra k E) (Kt : Set E) (A : Subalgebra k E) {r : ℕ} (xp : Fin r → E) (x α s : E) : Prop :=
  (α ∈ Kt ∧ IsIntegral A α) ∧ s ∈ A ∧ s ≠ 0 ∧ x = α / s ∧ IsUnitMulMonomial St xp s

theorem exists_hasMonomialDenominator (hS : S.IsStandard) {Ch : ExpansionChoices S} (hOK : Ch.IsValid) (h1 : CoefficientFieldLifts S) (hL2 : ValuationRingPreimageHenselian S)
    (hL4 : ScaledHenselizationPassesDown S) (hD5 : ChartScaledHenselizationIsRegular S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ}
    (hCM : S.IsScaleChoice Ch Cq c s0 M γT) (hMB : S.ChartMeetsRequirements Ch Cq c s0 M γT)
    [hreg : IsRegularLocalRing (S.chartInterKummer c (S.scaleExponent s0 M))]
    (hspan : Ideal.span {a : S.chartInterKummer c (S.scaleExponent s0 M) | (∃ i, (a : E) = S.chartMonomialCoord c i) ∨ (∃ p, (a : E) = S.residueEvalInv (c.normalizedCoord p)) ∨
      ∃ i, (a : E) = S.scaledParam (S.scaleExponent s0 M) i} = maximalIdeal (S.chartInterKummer c (S.scaleExponent s0 M)))
    (hdim : ringKrullDim (S.chartInterKummer c (S.scaleExponent s0 M)) = ((S.frame.valueRank + Fintype.card S.extendedTower.Index + S.dim : ℕ) : WithBot ℕ∞)) :
    ∀ x ∈ S.chartCoords c (S.scaleExponent s0 M), ∃ α s : E, HasMonomialDenominator (S.chartInterKummer c (S.scaleExponent s0 M)) (S.kummerExtension c) S.affineRing (S.chartMonomialCoord c) x α s := by
  classical
  have hc : c.IsTowerChart := hMB.1
  have hM := mv_mem_divisibleValueGroup_and_Lat hCM hMB
  have hMl : ∀ i, S.scaleExponent s0 M i ∈ c.lattice := fun i => (hM i).2
  set St := S.chartInterKummer c (S.scaleExponent s0 M) with hStdef
  have hAR := chartAlgebra_le_henselRing hS hOK hL4 h7 hCM hMB
  have hAK : ∀ a ∈ S.affineRing, a ∈ S.kummerExtension c := fun a ha => mem_kummerExtension_of_mem_baseField c (hS.affineRing_le ha)
  have hASt : ∀ a ∈ S.affineRing, a ∈ St := fun a ha => mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.2 ⟨hAR ha, hAK a ha⟩
  have hxp0 : ∀ i, S.chartMonomialCoord c i ≠ 0 := fun i => LiftAlgebra.X_ne_zero h1 hS (hc.isBaseChart.exponent_mem i)
  have hintA : ∀ a ∈ S.affineRing, IsIntegral S.affineRing a := fun a ha =>
    (isIntegral_algebraMap : IsIntegral S.affineRing (algebraMap S.affineRing E ⟨a, ha⟩))

  have hmuL : ∀ s ∈ Ch.residueNormalizedElements, s ∈ S.affineRing → S.residueEval s ≠ 0 → IsUnitMulMonomial St (S.chartMonomialCoord c) s := by
    intro s hsl hsA hev
    have hl : s / S.residueEvalInv (S.residueEval s) ∈ Ch.requiredList := Or.inl (Or.inr ⟨s, hsl, rfl⟩)
    have hmu := hMB.2.2.1 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hsl, rfl⟩))))) hev
    obtain ⟨-, v, hv, hv0, hvi, e⟩ :=
      exists_unit_mul_X_of_listed hS hOK h1 hL2 hL4 hD5 h7 hCM hMB (henselRing_le_Osh hS hL2 hD5 hc hM (hAR hsA)) hev hl hmu
    have hγQ := lat_subset_divisibleValueGroup hc _ hmu.2.1
    have hvK : v ∈ S.kummerExtension c := by
      have : v = s * (S.liftedMonomial (addValReal (S.residueEval s)))⁻¹ := by
        calc v = (v * S.liftedMonomial (addValReal (S.residueEval s))) * (S.liftedMonomial (addValReal (S.residueEval s)))⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ (LiftAlgebra.X_ne_zero h1 hS hγQ), mul_one]
          _ = s * (S.liftedMonomial (addValReal (S.residueEval s)))⁻¹ := by rw [← e]
      rw [this]; exact mul_mem (hAK s hsA) (inv_mem (x_mem_kummerExtension_of_mem_Lat hS h1 hc hmu.2.1))
    exact isUnitMulMonomial_of_unit_mul_X hS h1 h7 hc hMl hspan hdim hv hv0 hvi hvK hmu.2.1 e (hASt s hsA)
  have hnd := hOK.coordNumDen_spec
  have hndA : ∀ s ∈ Ch.coordNumDen, s ∈ S.affineRing := fun s hs => hnd.1 hs
  have hnd0 : ∀ s ∈ Ch.coordNumDen, s ≠ 0 := fun s hs h => hnd.2.1 s hs (by rw [h, ev_zero_of_isStandard hS])
  have hndMU : ∀ s ∈ Ch.coordNumDen, IsUnitMulMonomial St (S.chartMonomialCoord c) s := fun s hs =>
    hmuL s (Or.inr hs) (hndA s hs) (hnd.2.1 s hs)
  choose na hna nb hnb hfr using hnd.2.2
  set Q := ∏ p : S.CoordIndex, na p * nb p with hQdef
  have hQA : Q ∈ S.affineRing := prod_mem fun p _ => S.affineRing.mul_mem (hndA _ (hna p)) (hndA _ (hnb p))
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ => mul_ne_zero (hnd0 _ (hna p)) (hnd0 _ (hnb p))
  have hQMU : ∀ N : ℕ, IsUnitMulMonomial St (S.chartMonomialCoord c) (Q ^ N) := fun N =>
    isUnitMulMonomial_pow (isUnitMulMonomial_prod _ _ fun p _ => isUnitMulMonomial_mul (hndMU _ (hna p)) (hndMU _ (hnb p))) N
  set BA := awaySubalgebra S.affineRing Q hQA

  have hQsplit : ∀ p, Q = (na p * nb p) * ∏ q ∈ Finset.univ.erase p, (na q * nb q) := fun p =>
    (Finset.mul_prod_erase _ (fun q => na q * nb q) (Finset.mem_univ p)).symm
  have hrest : ∀ p, ∏ q ∈ Finset.univ.erase p, (na q * nb q) ∈ S.affineRing := fun p =>
    prod_mem fun q _ => S.affineRing.mul_mem (hndA _ (hna q)) (hndA _ (hnb q))
  have hcoBA : ∀ p, S.residueCoordLift p ∈ BA ∧ (S.residueCoordLift p)⁻¹ ∈ BA := by
    intro p
    have hb0 := hnd0 _ (hnb p)
    have ha0 := hnd0 _ (hna p)
    refine ⟨⟨1, ?_⟩, ⟨1, ?_⟩⟩
    · rw [hfr p, pow_one, hQsplit p]
      have : (na p * nb p * ∏ q ∈ Finset.univ.erase p, (na q * nb q)) * (na p / nb p) =
          na p * na p * ∏ q ∈ Finset.univ.erase p, (na q * nb q) := by field_simp
      rw [this]; exact S.affineRing.mul_mem (S.affineRing.mul_mem (hndA _ (hna p)) (hndA _ (hna p))) (hrest p)
    · rw [hfr p, pow_one, hQsplit p, inv_div]
      have : (na p * nb p * ∏ q ∈ Finset.univ.erase p, (na q * nb q)) * (nb p / na p) =
          nb p * nb p * ∏ q ∈ Finset.univ.erase p, (na q * nb q) := by field_simp
      rw [this]; exact S.affineRing.mul_mem (S.affineRing.mul_mem (hndA _ (hnb p)) (hndA _ (hnb p))) (hrest p)
  have hXHx : ∀ γ ∈ AddSubgroup.closure (Set.range fun j => addValReal (S.frame.valueCoord j)),
      S.liftedMonomial γ ∈ BA ∧ (S.liftedMonomial γ)⁻¹ ∈ BA ∧ γ ∈ divisibleValueGroup S.residueField := by
    intro γ hγ
    induction hγ using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have e : S.liftedMonomial (addValReal (S.frame.valueCoord i)) = S.residueCoordLift (.inl i) := by
        unfold liftedMonomial; rw [hS.frame_standard.2.valuePow_valueCoord, show S.frame.valueCoord i = S.residueCoord (.inl i) from rfl, Foliation.Curves.LocalToGlobal.residueEvalInv_residueCoord hS h1]
      rw [e]; exact ⟨(hcoBA _).1, (hcoBA _).2, valuation_frameCoord_mem_divisibleValueGroup hS i⟩
    | zero => rw [LiftAlgebra.X_zero h1 hS, inv_one]; exact ⟨BA.one_mem, BA.one_mem, zero_mem _⟩
    | add x y _ _ hx hy =>
      rw [LiftAlgebra.X_add h1 hS hx.2.2 hy.2.2, mul_inv]
      exact ⟨BA.mul_mem hx.1 hy.1, BA.mul_mem hx.2.1 hy.2.1, add_mem hx.2.2 hy.2.2⟩
    | neg x _ hx =>
      rw [LiftAlgebra.X_neg h1 hS hx.2.2, inv_inv]; exact ⟨hx.2.1, hx.1, neg_mem hx.2.2⟩
  have hNL := NL_pos_and_mul_mem_valueClosure hS hc
  have hXpow : ∀ γ ∈ c.lattice, S.liftedMonomial γ ^ S.latticeIndex c ∈ BA := by
    intro γ hγ
    rw [← LiftAlgebra.X_nsmul h1 hS (lat_subset_divisibleValueGroup hc γ hγ), nsmul_eq_mul]
    exact (hXHx _ (hNL.2 γ hγ)).1
  have hXint : ∀ γ ∈ c.lattice, ∃ N : ℕ, IsIntegral S.affineRing (Q ^ N * S.liftedMonomial γ) := fun γ hγ =>
    exists_pow_mul_isIntegral_of_pow_mem S.affineRing hQA hQ0 hNL.1 (hXpow γ hγ)
  have hQK : ∀ N : ℕ, Q ^ N ∈ S.kummerExtension c := fun N => hAK _ (S.affineRing.pow_mem hQA N)
  have hQint : ∀ N : ℕ, IsIntegral S.affineRing (Q ^ N) := fun N => hintA _ (S.affineRing.pow_mem hQA N)
  intro x hx
  rcases hx with ((hx | hx) | hx) | hx
  ·
    obtain ⟨j, rfl⟩ := hx
    have e : S.residueEvalInv (S.frame.residueCoord j) = na (.inr (.inl j)) / nb (.inr (.inl j)) := by
      rw [show S.frame.residueCoord j = S.residueCoord (.inr (.inl j)) from rfl, Foliation.Curves.LocalToGlobal.residueEvalInv_residueCoord hS h1, hfr]
    exact ⟨_, _, ⟨hAK _ (hndA _ (hna _)), hintA _ (hndA _ (hna _))⟩, hndA _ (hnb _), hnd0 _ (hnb _), e,
      hndMU _ (hnb _)⟩
  ·
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨N, hN⟩ := hXint _ (AddSubgroup.subset_closure (Set.mem_range_self i))
    refine ⟨Q ^ N * S.chartMonomialCoord c i, Q ^ N, ⟨mul_mem (hQK N) (chartMonomialCoord_mem_kummerExtension c i), hN⟩, S.affineRing.pow_mem hQA N,
      pow_ne_zero _ hQ0, ?_, hQMU N⟩
    field_simp
  ·
    obtain ⟨p, rfl⟩ := hx
    set q : S.CoordIndex := .inr (.inr p)
    have hly : S.residueEvalInv (S.extendedTower.elemAt p) = na q / nb q := by
      rw [show S.extendedTower.elemAt p = S.residueCoord q from rfl, Foliation.Curves.LocalToGlobal.residueEvalInv_residueCoord hS h1, hfr]
    have hDn := hOK.towerDenominator_spec p (c.center p)
    have haK := Foliation.Curves.LocalToGlobal.towerChart_center_mem_algClosureInCompletion hS h1 hc p
    have hDK : Ch.towerDenominator p (c.center p) ∈ algClosureInCompletion S.residueField :=
      (up_mem_awaySubalgebra_of_mem_adjoin hS h1 BA p.1.val (fun r => (hcoBA r).1)
        (Algebra.adjoin_mono Set.inter_subset_right hDn.1)).1
    have hDBA : S.residueEvalInv (Ch.towerDenominator p (c.center p)) ∈ BA :=
      (up_mem_awaySubalgebra_of_mem_adjoin hS h1 BA p.1.val (fun r => (hcoBA r).1)
        (Algebra.adjoin_mono Set.inter_subset_right hDn.1)).2
    have hDaK : Ch.towerDenominator p (c.center p) * c.center p ∈ algClosureInCompletion S.residueField := mul_mem hDK haK
    obtain ⟨pol, hpm, hpc, hpe⟩ := isIntegral_up_of_isIntegral_adjoin hS h1 BA p.1.val (fun r => (hcoBA r).1) hDaK
      (hDn.2.2 (Foliation.Curves.LocalToGlobal.isIntegral_towerChart_center hS hc p).isAlgebraic)
    obtain ⟨N1, hN1⟩ := exists_pow_mul_isIntegral_of_monic_root S.affineRing hQA hQ0 pol hpm hpc hpe
    rw [LiftAlgebra.up_mul h1 hS hDK haK] at hN1
    obtain ⟨N3, hN3⟩ := hDBA
    obtain ⟨N2, hN2⟩ := hXint _ (neg_mem (hc.radius_mem_lattice p))
    have hD0 : S.residueEvalInv (Ch.towerDenominator p (c.center p)) ≠ 0 := LiftAlgebra.up_ne_zero h1 hS hDK hDn.2.1
    have hb0 := hnd0 _ (hnb q)
    have hρQ := lat_subset_divisibleValueGroup hc _ (hc.radius_mem_lattice p)

    set sD := Q ^ N3 * S.residueEvalInv (Ch.towerDenominator p (c.center p)) with hsD
    set s := nb q * sD * Q ^ (N1 + N2) with hs
    have hsA : s ∈ S.affineRing := S.affineRing.mul_mem (S.affineRing.mul_mem (hndA _ (hnb q)) hN3) (S.affineRing.pow_mem hQA _)
    have hs0 : s ≠ 0 := mul_ne_zero (mul_ne_zero hb0 (mul_ne_zero (pow_ne_zero _ hQ0) hD0)) (pow_ne_zero _ hQ0)
    have hsDMU : IsUnitMulMonomial St (S.chartMonomialCoord c) sD := by
      obtain ⟨v, hv, hv0, hvi, hvD⟩ := up_eq_unit_mul_X_of_isMonomialTimesUnit hS h1 h7 hc (S.scaleExponent s0 M) (le_of_lt p.1.isLt)
        (hMB.2.2.2.2.2.1 p)
      obtain ⟨uQ, eQ, huQ, huQ0, huQi, hQe⟩ := hQMU N3
      have hγD := (hMB.2.2.2.2.2.1 p).2.1
      have hγQ : (∑ i, eQ i • c.exponent i) ∈ c.lattice :=
        AddSubgroup.sum_mem _ fun i _ => nsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) _
      have hXeQ : ∏ i, S.chartMonomialCoord c i ^ eQ i = S.liftedMonomial (∑ i, eQ i • c.exponent i) := by
        rw [LiftAlgebra.X_sum h1 hS _ _ (fun i => nsmul_mem (hc.isBaseChart.exponent_mem i) _)]
        exact Finset.prod_congr rfl fun i _ => (LiftAlgebra.X_nsmul h1 hS (hc.isBaseChart.exponent_mem i) _).symm
      have hzeq : sD = (uQ * v) * S.liftedMonomial (∑ i, eQ i • c.exponent i + addValReal (Ch.towerDenominator p (c.center p))) := by
        rw [hsD, hQe, hvD, hXeQ, LiftAlgebra.X_add h1 hS (lat_subset_divisibleValueGroup hc _ hγQ) (lat_subset_divisibleValueGroup hc _ hγD)]; ring
      have hX0 := LiftAlgebra.X_ne_zero h1 hS (lat_subset_divisibleValueGroup hc _ (add_mem hγQ hγD))
      have hvK : uQ * v ∈ S.kummerExtension c := by
        have : uQ * v = sD * (S.liftedMonomial (∑ i, eQ i • c.exponent i + addValReal (Ch.towerDenominator p (c.center p))))⁻¹ := by
          rw [hzeq]; field_simp
        rw [this]; exact mul_mem (hAK _ hN3) (inv_mem (x_mem_kummerExtension_of_mem_Lat hS h1 hc (add_mem hγQ hγD)))
      exact isUnitMulMonomial_of_unit_mul_X hS h1 h7 hc hMl hspan hdim (Subalgebra.mul_mem _ (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 huQ).1 hv)
        (mul_ne_zero huQ0 hv0) (by rw [mul_inv]; exact Subalgebra.mul_mem _ (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 huQi).1 hvi) hvK
        (add_mem hγQ hγD) hzeq (hASt _ hN3)
    have hsMU : IsUnitMulMonomial St (S.chartMonomialCoord c) s := isUnitMulMonomial_mul (isUnitMulMonomial_mul (hndMU _ (hnb q)) hsDMU) (hQMU _)
    refine ⟨s * S.residueEvalInv (c.normalizedCoord p), s, ⟨mul_mem (hAK s hsA) (up_towerCoord_mem_kummerExtension hS h1 hc p), ?_⟩, hsA, hs0,
      by field_simp, hsMU⟩

    have hexpr : s * S.residueEvalInv (c.normalizedCoord p) = (sD * Q ^ N1 * na q - nb q * Q ^ N3 * (Q ^ N1 *
        (S.residueEvalInv (Ch.towerDenominator p (c.center p)) * S.residueEvalInv (c.center p)))) * (Q ^ N2 * S.liftedMonomial (-(c.radius p))) := by
      rw [up_towerCoord_eq hS h1 hc p, hly, LiftAlgebra.X_neg h1 hS hρQ, hs, hsD, pow_add]
      field_simp
    rw [hexpr]
    refine IsIntegral.mul (IsIntegral.sub ?_ ?_) hN2
    · exact hintA _ (S.affineRing.mul_mem (S.affineRing.mul_mem hN3 (S.affineRing.pow_mem hQA N1)) (hndA _ (hna q)))
    · exact IsIntegral.mul (hintA _ (S.affineRing.mul_mem (hndA _ (hnb q)) (S.affineRing.pow_mem hQA N3))) hN1
  ·
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨hsIA, hsI0, hsIint⟩ := hOK.paramIntegralityFactor_spec i
    obtain ⟨N, hN⟩ := hXint _ (neg_mem (hMl i))
    have hsMU : IsUnitMulMonomial St (S.chartMonomialCoord c) (Ch.paramIntegralityFactor i) := hmuL _ (Or.inl (Or.inr ⟨i, rfl⟩)) hsIA hsI0
    have hsI0' : Ch.paramIntegralityFactor i ≠ 0 := fun h => hsI0 (by rw [h, ev_zero_of_isStandard hS])
    have hMQ := (hM i).1
    refine ⟨(Ch.paramIntegralityFactor i * S.regularParams i) * (Q ^ N * S.liftedMonomial (-(S.scaleExponent s0 M i))), Ch.paramIntegralityFactor i * Q ^ N,
      ⟨mul_mem (mul_mem (hAK _ hsIA) (normalBasis_mem_kummerExtension hS c i))
        (mul_mem (hQK N) (x_mem_kummerExtension_of_mem_Lat hS h1 hc (neg_mem (hMl i)))), IsIntegral.mul hsIint hN⟩,
      S.affineRing.mul_mem hsIA (S.affineRing.pow_mem hQA N), mul_ne_zero hsI0' (pow_ne_zero _ hQ0), ?_,
      isUnitMulMonomial_mul hsMU (hQMU N)⟩
    unfold scaledParam
    rw [LiftAlgebra.X_neg h1 hS hMQ]
    field_simp

end

end Foliation.Curves.LocalToGlobal
