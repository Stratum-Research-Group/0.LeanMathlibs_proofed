import Foliation.AllRanks.Local.LieAlgebroid.ResidueAlgebroidStatements
import Foliation.AllRanks.Local.LieAlgebroid.FoliationLogDerivationBracket

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

section

open Curves.Local.Derivations Splitting

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem nu_neg_one : addVal (-1 : Ω) = 0 := by
  simp [addVal]

theorem phi_neg {K : IntermediateField k Ω} {F : MonomialFrame K} (h15 : MaxThickTowerDerivationStructure K F) (θ : Derivation k Ω Ω) :
    derivationOrder (-θ) = derivationOrder θ := by
  have := phi_smul_of_maxThickTowerDerivationStructure h15 θ (h := (-1 : Ω)) (neg_ne_zero.2 one_ne_zero)
  rw [neg_one_smul, nu_neg_one, zero_add] at this
  exact this

theorem phi_add_eq_of_lt {K : IntermediateField k Ω} {F : MonomialFrame K} (h15 : MaxThickTowerDerivationStructure K F) {θ θ' : Derivation k Ω Ω}
    (hlt : derivationOrder θ < derivationOrder θ') : derivationOrder (θ + θ') = derivationOrder θ := by
  have h1 : min (derivationOrder θ) (derivationOrder θ') ≤ derivationOrder (θ + θ') := min_phi_le_phi_add_of_maxThickTowerDerivationStructure h15 _ _
  rw [min_eq_left hlt.le] at h1
  have h2 : min (derivationOrder (θ + θ')) (derivationOrder (-θ')) ≤ derivationOrder (θ + θ' + -θ') := min_phi_le_phi_add_of_maxThickTowerDerivationStructure h15 _ _
  rw [add_neg_cancel_right, phi_neg h15] at h2
  refine le_antisymm ?_ h1
  rcases min_le_iff.1 h2 with h | h
  · exact h
  · exact absurd (lt_of_lt_of_le hlt h) (lt_irrefl _)

theorem hat_add (A : AlgebroidData k Ω) (X Y : Fin A.ρ → Ω) : A.anchor (X + Y) = A.anchor X + A.anchor Y := by
  simp only [AlgebroidData.anchor, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem hat_smul (A : AlgebroidData k Ω) (c : Ω) (X : Fin A.ρ → Ω) : A.anchor (c • X) = c • A.anchor X := by
  simp only [AlgebroidData.anchor, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

end

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing LieAlgebroid Foliation.AllRanks.Local.LieAlgebroid Splitting in

theorem derivationOrder_and_boundaryBracket : PhiUltrametricAndBracketCompatible.{u} := by
  refine ⟨?_, ?_⟩
  · intro k Ω _ _ _ _ _ K F A hstd _
    have h15 := Foliation.AllRanks.Local.LieAlgebroid.maxThickTowerDerivationStructure_of_isStandardFramedSetup hstd
    refine ⟨fun X Y => ⟨?_, fun hne => ?_⟩, fun c X hc => ?_, fun X => ?_⟩
    · unfold Splitting.AlgebroidData.anchorOrder
      rw [hat_add]
      exact Curves.Local.Derivations.min_phi_le_phi_add_of_maxThickTowerDerivationStructure h15 _ _
    · unfold Splitting.AlgebroidData.anchorOrder at hne ⊢
      rw [hat_add]
      rcases lt_or_gt_of_ne hne with h | h
      · rw [phi_add_eq_of_lt h15 h, min_eq_left h.le]
      · rw [add_comm, phi_add_eq_of_lt h15 h, min_eq_right h.le]
    · unfold Splitting.AlgebroidData.anchorOrder
      rw [hat_smul]
      exact Curves.Local.Derivations.phi_smul_of_maxThickTowerDerivationStructure h15 _ hc
    · unfold Splitting.AlgebroidData.anchorOrder Splitting.AlgebroidData.anchorOrderOnBase Curves.Local.Derivations.derivationOrderOn
      exact le_iInf₂ fun a ha => Curves.Local.Derivations.phi_le_nu_apply_sub_nu _ (Curves.Local.Derivations.intermediateField_coe_ne_zero _ ha)
  · intro k Ω E _ _ _ _ _ _ _ n ρ D ch hok hic anc cst ab hanc hcst hab a b i
    have hv : D.IsValidWithoutGoodOrDensity n ρ := hok.isValid.1.toIsValidWithoutGoodOrDensity
    have hb := hok.isHomogeneousBasis
    have hX := hb.inTTxi
    obtain ⟨C, hCmem, hCe, hCr⟩ := hcst a b
    by_cases hn : D.n i = 0
    · have h0 : ∀ j, ab j i = 0 := fun j => by
        have := hab j i
        rw [hn, div_zero] at this
        exact isResidue_unique hv this (isResidue_zero hv)
      simp [h0]
    · set q : Fin ρ → E := fun j => ch.basis j (D.n i) / D.n i with hq
      have hXq : ∀ j, ch.basis j (D.n i) = D.n i * q j := fun j => by
        simp only [hq]; field_simp
      have e1 : ⁅ch.basis a, ch.basis b⁆ (D.n i) / D.n i = ch.basis a (q b) - ch.basis b (q a) := by
        rw [Derivation.commutator_apply, hXq b, hXq a, Derivation.leibniz, Derivation.leibniz, hXq a, hXq b]
        simp only [smul_eq_mul]
        field_simp
        ring
      have e2 : ⁅ch.basis a, ch.basis b⁆ (D.n i) / D.n i = ∑ m, C m * q m := by
        rw [hCe, Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply, Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => mul_div_assoc _ _ _
      have hL : IsResidue D (⁅ch.basis a, ch.basis b⁆ (D.n i) / D.n i) (∑ m, cst a b m * ab m i) := by
        rw [e2]; exact isResidue_sum hv _ _ _ fun m _ => isResidue_mul hv (hCr m) (hab m i)
      have hR : IsResidue D (⁅ch.basis a, ch.basis b⁆ (D.n i) / D.n i) (anc a (ab b i) - anc b (ab a i)) := by
        rw [e1]
        exact isResidue_sub hv (Foliation.AllRanks.Local.LieAlgebroid.isResidue_apply_of_isResidueDerivation hv (hX a) (hanc a) (hab b i)) (Foliation.AllRanks.Local.LieAlgebroid.isResidue_apply_of_isResidueDerivation hv (hX b) (hanc b) (hab a i))
      exact isResidue_unique hv hL hR

end Foliation.AllRanks.Local.LieAlgebroid
