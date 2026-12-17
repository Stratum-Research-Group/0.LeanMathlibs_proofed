import Mathlib
import Foliation.AllRanks.Local.GoodLocus.PowerSeriesArcWeightedOrder

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open MvPowerSeries Statement.RationalCharts CodimOne.PowerSeries CodimOne.ClosedForms TerminalCase

theorem not_nilpotent_normalLinearPart_of_isStronglyGood : NoNilpotentNormalVanishingOnCurve.{u} := by
  classical
  intro K _ _ _ n ρ TT hTT hSG δ hδ hδt a Lm ⟨j0, hj0⟩ hY hnil
  set I := curveIdeal K n with hIdef
  set Y := ∑ j, a j • δ j with hYdef
  have hYt : Y (X none) = 0 := by
    rw [hYdef, CodimOne.PowerSeries.derivation_sum_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [Derivation.smul_apply, hδt, smul_zero]

  set Nm : Matrix (Fin n) (Fin n) (PowerSeries K) := Lm.map (restrictXZero K n) with hNm
  have hNnil : IsNilpotent Nm := ⟨n, by
    have e : Nm ^ n = (restrictXZero K n).toRingHom.mapMatrix (Lm ^ n) := by rw [map_pow]; rfl
    rw [e]
    refine Matrix.ext fun i l => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply]
    exact restrictXZero_eq_zero_of_mem_curveIdeal (hnil i l)⟩
  obtain ⟨P0, hP0, htri⟩ := exists_conj_nilpotent_strictUpperTriangular n Nm hNnil
  have h1 : P0 * P0⁻¹ = 1 := Matrix.mul_nonsing_inv P0 hP0
  have h2 : P0⁻¹ * P0 = 1 := Matrix.nonsing_inv_mul P0 hP0
  set Φ := linearCoordChange P0 with hΦ
  set Ψ := linearCoordChange P0⁻¹ with hΨ
  have hΦΨ : ∀ g, Φ (Ψ g) = g := fun g => by rw [hΦ, hΨ, linearCoordChange_comp, h2, linearCoordChange_one]
  have hΨΦ : ∀ g, Ψ (Φ g) = g := fun g => by rw [hΦ, hΨ, linearCoordChange_comp, h1, linearCoordChange_one]

  let Zl : MvPowerSeries (Option (Fin n)) K →ₗ[K] MvPowerSeries (Option (Fin n)) K :=
    Ψ.toLinearMap ∘ₗ Y.toLinearMap ∘ₗ Φ.toLinearMap
  let Z : Derivation K (MvPowerSeries (Option (Fin n)) K) (MvPowerSeries (Option (Fin n)) K) :=
    Derivation.mk' Zl fun p q => by
      show Ψ (Y (Φ (p * q))) = p • Ψ (Y (Φ q)) + q • Ψ (Y (Φ p))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hΨΦ, hΨΦ, smul_eq_mul, smul_eq_mul]
  have hZ : ∀ g, Z g = Ψ (Y (Φ g)) := fun _ => rfl
  have hZt : Z (X none) = 0 := by rw [hZ, hΦ, linearCoordChange_X]; show Ψ (Y (X none)) = 0; rw [hYt, map_zero]

  set Lm2 : Matrix (Fin n) (Fin n) (MvPowerSeries (Option (Fin n)) K) :=
    P0.map (includeTVariable K n) * Lm.map Ψ * P0⁻¹.map (includeTVariable K n) with hLm2
  have hZx : ∀ i, Z (X (some i)) - ∑ r, Lm2 i r * X (some r) ∈ I ^ 2 := by
    intro i
    have e1 : Z (X (some i)) = ∑ l, includeTVariable K n (P0 i l) * Ψ (Y (X (some l))) := by
      rw [hZ, hΦ, linearCoordChange_X]
      show Ψ (Y (∑ l, includeTVariable K n (P0 i l) * X (some l))) = _
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Derivation.leibniz, derivation_includeTVariable_eq_zero Y hYt, smul_zero, add_zero, smul_eq_mul, map_mul, hΨ, linearCoordChange_includeTVariable]
    set A := Lm.map Ψ * P0⁻¹.map (includeTVariable K n) with hA
    have e2' : ∀ l, ∑ m, Ψ (Lm l m * X (some m)) = ∑ r, A l r * X (some r) := by
      intro l
      rw [hA, hΨ]
      simp_rw [map_mul, linearCoordChange_X]
      show ∑ m, linearCoordChange P0⁻¹ (Lm l m) * ∑ r, includeTVariable K n (P0⁻¹ m r) * X (some r) = _
      simp_rw [Matrix.mul_apply, Matrix.map_apply, Finset.mul_sum, Finset.sum_mul, ← _root_.mul_assoc]
      rw [Finset.sum_comm]
    have e2 : ∀ l, Ψ (Y (X (some l))) = ∑ r, A l r * X (some r) + Ψ (Y (X (some l)) - ∑ m, Lm l m * X (some m)) := by
      intro l
      rw [map_sub, map_sum, e2']; ring
    have eS : ∑ r, Lm2 i r * X (some r) = ∑ l, includeTVariable K n (P0 i l) * ∑ r, A l r * X (some r) := by
      rw [hLm2, Matrix.mul_assoc, ← hA]
      simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum, _root_.mul_assoc]
      exact Finset.sum_comm
    have e3 : Z (X (some i)) - ∑ r, Lm2 i r * X (some r) =
        ∑ l, includeTVariable K n (P0 i l) * Ψ (Y (X (some l)) - ∑ m, Lm l m * X (some m)) := by
      rw [e1, eS, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [e2 l]; ring
    rw [e3]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (linearCoordChange_mem_curveIdeal_sq _ (hY l))
  have hLm2I : ∀ i r, r ≤ i → Lm2 i r ∈ I := by
    intro i r hri
    apply mem_curveIdeal_of_restrictXZero_eq_zero
    have : Lm2.map (restrictXZero K n) = P0 * Nm * P0⁻¹ := by
      rw [hLm2, Matrix.map_mul, Matrix.map_mul, Matrix.map_map, Matrix.map_map, Matrix.map_map, hNm]
      congr 2
      · ext; simp [restrictXZero_includeTVariable]
      · ext; simp [hΨ, restrictXZero_linearCoordChange]
      · ext; simp [restrictXZero_includeTVariable]
    have := congrFun (congrFun this i) r
    rw [Matrix.map_apply] at this
    rw [this]; exact htri i r hri

  have hΨa : Ψ (a j0) ∉ I := fun h => hj0 (mem_curveIdeal_of_restrictXZero_eq_zero _ (by rw [← restrictXZero_linearCoordChange P0⁻¹, ← hΨ]; exact restrictXZero_eq_zero_of_mem_curveIdeal h))
  obtain ⟨d0, hd0, hc0⟩ := exists_coeff_ne_zero_of_notMem_curveIdeal (Ψ (a j0)) hΨa
  set c := d0 none with hc
  set L := c + 1 with hL
  set w := arcWeights n L with hw
  have hw1 : ∀ v, 1 ≤ w v := by
    intro v; cases v with
    | none => simp [hw, arcWeights]
    | some i => simp only [hw, arcWeights, Option.elim]; nlinarith
  have hwd0 : Finsupp.weight w d0 = c := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by intro; simp), Fintype.sum_option]
    simp [hd0, hw, arcWeights, hc]
  have ha0 : (Ψ (a j0)).weightedOrder w ≤ c := by rw [← hwd0]; exact weightedOrder_le w hc0
  have hraise := weightedOrder_arcWeights_add_le_derivation Z hZt Lm2 hZx hLm2I L

  let ν : AddValuation (MvPowerSeries (Option (Fin n)) K) (WithTop ℤ) := (weightedOrderAddValuation (K := K) w).comap Ψ.toRingHom
  have hν : ∀ f, ν f = enatToWithTopInt ((Ψ f).weightedOrder w) := fun f => rfl
  have hle : nonZeroDivisors (MvPowerSeries (Option (Fin n)) K) ≤
      (show Valuation (MvPowerSeries (Option (Fin n)) K) WeightedOrderValueGroup from ν).supp.primeCompl := by
    intro s hs hsupp
    have h0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
    have : ν s = ⊤ := (AddValuation.mem_supp_iff _ s).1 hsupp
    rw [hν] at this
    have hne : (Ψ s).weightedOrder w ≠ ⊤ := by
      rw [ne_eq, weightedOrder_eq_top_iff]
      intro h; apply h0; rw [← hΦΨ s, h, map_zero]
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
    rw [← hm, enatToWithTopInt_coe] at this
    exact WithTop.coe_ne_top this
  let μv : Valuation (FormalMeromorphic K (Option (Fin n))) WeightedOrderValueGroup :=
    (show Valuation (MvPowerSeries (Option (Fin n)) K) WeightedOrderValueGroup from ν).extendToLocalization hle (FormalMeromorphic K (Option (Fin n)))
  let μ : AddValuation (FormalMeromorphic K (Option (Fin n))) (WithTop ℤ) := μv
  set alg := algebraMap (MvPowerSeries (Option (Fin n)) K) (FormalMeromorphic K (Option (Fin n))) with halg
  have hμ : ∀ f, μ (alg f) = enatToWithTopInt ((Ψ f).weightedOrder w) := fun f =>
    Valuation.extendToLocalization_apply_map_apply (show Valuation (MvPowerSeries (Option (Fin n)) K) WeightedOrderValueGroup from ν) hle _ f
  have hpos0 : ∀ f : MvPowerSeries (Option (Fin n)) K, 0 ≤ μ (alg f) := fun f => by rw [hμ]; exact enatToWithTopInt_nonneg _
  have hpos1 : ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Option (Fin n)) K), 0 < μ (alg f) := by
    intro f hf
    have hcc : constantCoeff f = 0 := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
        isUnit_iff_ne_zero, not_not] at hf
      exact hf
    rw [hμ]
    have := enatToWithTopInt_mono (one_le_weightedOrder_of_constantCoeff w hw1 (Ψ f) (by rw [hΨ]; exact constantCoeff_linearCoordChange_eq_zero _ f hcc))
    rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) by rfl, enatToWithTopInt_coe] at this
    exact lt_of_lt_of_le (by exact_mod_cast (zero_lt_one : (0 : ℤ) < 1)) this
  set T : MvPowerSeries (Option (Fin n)) K := X none ^ L with hT
  have hT0 : alg T ≠ 0 := by
    rw [halg]; exact (IsFractionRing.injective (MvPowerSeries _ K) (FormalMeromorphic K _)).ne_iff.2
      (pow_ne_zero _ (TerminalCase.mvPowerSeries_X_ne_zero none)) |>.trans_eq (map_zero _)
  have hΨT : Ψ T = T := by rw [hT, map_pow, hΨ, linearCoordChange_X]; rfl
  have hμT : μ (alg T) = ((L : ℤ) : WithTop ℤ) := by
    rw [hμ, hΨT, hT, weightedOrder_X_pow_eq, show w none = 1 from rfl, _root_.mul_one, enatToWithTopInt_coe]
  set cc : Fin ρ → FormalMeromorphic K (Option (Fin n)) := fun j => alg (a j) / alg T with hccdef
  have hsum : ∀ f, (∑ j, cc j * fractionRingDerivation (δ j) (alg f)) * alg T = alg (Y f) := by
    intro f
    have e1 : ∀ j, cc j * fractionRingDerivation (δ j) (alg f) = alg (a j * δ j f) / alg T := by
      intro j; rw [hccdef, halg, fractionRingDerivation_algebraMap, div_mul_eq_mul_div, ← map_mul]
    rw [Finset.sum_congr rfl fun j _ => e1 j, ← Finset.sum_div, ← map_sum, div_mul_cancel₀ _ hT0]
    congr 1
    rw [hYdef, CodimOne.PowerSeries.derivation_sum_apply]; rfl
  have hineq : ∀ f, μ (alg f) ≤ μ (∑ j, cc j * fractionRingDerivation (δ j) (alg f)) := by
    intro f
    have e := congrArg μ (hsum f)
    rw [AddValuation.map_mul, hμT] at e
    have h1 : μ (alg f) + ((L : ℤ) : WithTop ℤ) ≤ μ (alg (Y f)) := by
      rw [hμ, hμ]
      have e4 : Ψ (Y f) = Z (Ψ f) := by rw [hZ, hΦΨ]
      rw [e4]
      have := enatToWithTopInt_mono (hraise (Ψ f))
      rwa [enatToWithTopInt_add, enatToWithTopInt_coe] at this
    rw [← e] at h1
    exact (WithTop.add_le_add_iff_right (WithTop.coe_ne_top)).1 h1
  have key := valuation_coeffs_nonneg_powerSeries K (Option (Fin n)) ∅ TT ρ hTT hSG δ hδ μ hpos0 hpos1 cc hineq j0
  have e2 : cc j0 * alg T = alg (a j0) := div_mul_cancel₀ _ hT0
  have e3 := congrArg μ e2
  rw [AddValuation.map_mul, hμT, hμ] at e3
  have h4 : ((L : ℤ) : WithTop ℤ) ≤ enatToWithTopInt ((Ψ (a j0)).weightedOrder w) := by
    rw [← e3]; exact le_add_of_nonneg_left key
  have h5 : enatToWithTopInt ((Ψ (a j0)).weightedOrder w) ≤ enatToWithTopInt (c : ℕ∞) := enatToWithTopInt_mono ha0
  rw [enatToWithTopInt_coe] at h5
  have h6 : ((L : ℤ) : WithTop ℤ) ≤ ((c : ℤ) : WithTop ℤ) := le_trans h4 h5
  have h7 : (L : ℤ) ≤ c := by exact_mod_cast h6
  omega

end Foliation.AllRanks.Local.GoodLocus
