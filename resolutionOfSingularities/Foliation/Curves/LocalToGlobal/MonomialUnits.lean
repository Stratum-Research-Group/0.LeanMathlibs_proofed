import Foliation.Curves.LocalToGlobal.ClearingDenominators

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

def IsUnitMulMonomial (St : Subalgebra k E) {r : ℕ} (xp : Fin r → E) (z : E) : Prop :=
  ∃ (u : E) (e : Fin r → ℕ), u ∈ St ∧ u ≠ 0 ∧ u⁻¹ ∈ St ∧ z = u * ∏ i, xp i ^ e i

theorem isUnitMulMonomial_mul {St : Subalgebra k E} {r : ℕ} {xp : Fin r → E} {a b : E} (ha : IsUnitMulMonomial St xp a) (hb : IsUnitMulMonomial St xp b) :
    IsUnitMulMonomial St xp (a * b) := by
  obtain ⟨u, e, hu, hu0, hui, rfl⟩ := ha
  obtain ⟨u', e', hu', hu0', hui', rfl⟩ := hb
  refine ⟨u * u', e + e', St.mul_mem hu hu', mul_ne_zero hu0 hu0', by rw [mul_inv]; exact St.mul_mem hui hui', ?_⟩
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]; ring

theorem isUnitMulMonomial_pow {St : Subalgebra k E} {r : ℕ} {xp : Fin r → E} {a : E} (ha : IsUnitMulMonomial St xp a) (n : ℕ) :
    IsUnitMulMonomial St xp (a ^ n) := by
  induction n with
  | zero => exact ⟨1, 0, St.one_mem, one_ne_zero, by rw [inv_one]; exact St.one_mem, by simp⟩
  | succ n ih => rw [pow_succ]; exact isUnitMulMonomial_mul ih ha

theorem isUnitMulMonomial_ne_zero {St : Subalgebra k E} {r : ℕ} {xp : Fin r → E} (hx : ∀ i, xp i ≠ 0) {a : E} (ha : IsUnitMulMonomial St xp a) :
    a ≠ 0 := by
  obtain ⟨u, e, -, hu0, -, rfl⟩ := ha
  exact mul_ne_zero hu0 (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx i))

section

variable {S : StrictHenselianSetting k Ω E}

theorem up_eq_unit_mul_X_of_isMonomialTimesUnit (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    (M : Fin S.dim → ℝ) {j : ℕ} (hj : j ≤ S.extendedTower.numBlocks) {γ : ℝ} {h : Ω} (hmu : c.IsMonomialTimesUnit j γ h) :
    ∃ v ∈ S.chartScaledHenselization c M, v ≠ 0 ∧ v⁻¹ ∈ S.chartScaledHenselization c M ∧ S.residueEvalInv h = v * S.liftedMonomial γ := by
  obtain ⟨hne, hγL, hg, hg', -⟩ := hmu
  have hγQ := lat_subset_divisibleValueGroup hc _ hγL
  have hF := hS.frame_standard.2
  have hgJ := towerRing_mono c hj hg
  have hg'J := towerRing_mono c hj hg'
  have hgK := mem_Ka_of_mem_towerRing_top hS h7 hc hgJ
  have hg'K := mem_Ka_of_mem_towerRing_top hS h7 hc hg'J
  have hprod : S.residueEvalInv (S.frame.valuePow (-γ) * h) * S.residueEvalInv (S.frame.valuePow γ * h⁻¹) = 1 := by
    rw [← LiftAlgebra.up_mul h1 hS hgK hg'K]
    have e0 := hF.valuePow_add (-γ) ((divisibleValueGroup S.residueField).neg_mem hγQ) γ hγQ
    rw [neg_add_cancel, LiftAlgebra.xpow_zero hS] at e0
    have : S.frame.valuePow (-γ) * h * (S.frame.valuePow γ * h⁻¹) = 1 := by
      calc _ = (S.frame.valuePow (-γ) * S.frame.valuePow γ) * (h * h⁻¹) := by ring
        _ = 1 := by rw [← e0, mul_inv_cancel₀ hne, one_mul]
    rw [this, LiftAlgebra.up_one h1 hS]
  have hv0 : S.residueEvalInv (S.frame.valuePow (-γ) * h) ≠ 0 := by intro e; rw [e, zero_mul] at hprod; exact zero_ne_one hprod
  refine ⟨S.residueEvalInv (S.frame.valuePow (-γ) * h), up_mem_henselRing h1 hS h7 hc M hgJ, hv0, ?_, ?_⟩
  · rw [← (eq_inv_of_mul_eq_one_right hprod)]; exact up_mem_henselRing h1 hS h7 hc M hg'J
  · have hhK : h ∈ algClosureInCompletion S.residueField := by
      have : h = S.frame.valuePow γ * (S.frame.valuePow (-γ) * h) := by
        rw [← mul_assoc, ← hF.valuePow_add _ hγQ _ ((divisibleValueGroup S.residueField).neg_mem hγQ), add_neg_cancel, LiftAlgebra.xpow_zero hS, one_mul]
      rw [this]; exact mul_mem (hF.valuePow_mem _ hγQ) hgK
    have e1 : h = S.frame.valuePow γ * (S.frame.valuePow (-γ) * h) := by
      rw [← mul_assoc, ← hF.valuePow_add _ hγQ _ ((divisibleValueGroup S.residueField).neg_mem hγQ), add_neg_cancel, LiftAlgebra.xpow_zero hS, one_mul]
    conv_lhs => rw [e1]
    rw [LiftAlgebra.up_mul h1 hS (hF.valuePow_mem _ hγQ) hgK, mul_comm]
    rfl

theorem isUnitMulMonomial_of_unit_mul_X (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ c.lattice) [hreg : IsRegularLocalRing (S.chartInterKummer c M)]
    (hspan : Ideal.span {a : S.chartInterKummer c M | (∃ i, (a : E) = S.chartMonomialCoord c i) ∨ (∃ p, (a : E) = S.residueEvalInv (c.normalizedCoord p)) ∨
      ∃ i, (a : E) = S.scaledParam M i} = maximalIdeal (S.chartInterKummer c M))
    (hdim : ringKrullDim (S.chartInterKummer c M) = ((S.frame.valueRank + Fintype.card S.extendedTower.Index + S.dim : ℕ) : WithBot ℕ∞))
    {v z : E} (hv : v ∈ S.chartScaledHenselization c M) (hv0 : v ≠ 0) (hvi : v⁻¹ ∈ S.chartScaledHenselization c M) (hvK : v ∈ S.kummerExtension c) {γ : ℝ}
    (hγ : γ ∈ c.lattice) (hz : z = v * S.liftedMonomial γ) (hzS : z ∈ S.chartInterKummer c M) : IsUnitMulMonomial (S.chartInterKummer c M) (S.chartMonomialCoord c) z := by
  obtain ⟨b, hb⟩ := exists_X_eq_prod_chartMonomialCoord_zpow h1 hS c hc hγ
  have hvS : v ∈ S.chartInterKummer c M := mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.2 ⟨hv, hvK⟩
  have hviS : v⁻¹ ∈ S.chartInterKummer c M := mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.2 ⟨hvi, inv_mem hvK⟩
  have hz' : v * ∏ i, S.chartMonomialCoord c i ^ b i ∈ S.chartInterKummer c M := by rw [← hb, ← hz]; exact hzS
  have hnn := monomial_exponents_nonneg_of_mem_Stil hS h1 h7 hc hM hspan hdim hvS hv0 hviS b hz'
  refine ⟨v, fun i => (b i).toNat, hvS, hv0, hviS, ?_⟩
  rw [hz, hb]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, Int.toNat_of_nonneg (hnn i)]

end

end Foliation.Curves.LocalToGlobal
