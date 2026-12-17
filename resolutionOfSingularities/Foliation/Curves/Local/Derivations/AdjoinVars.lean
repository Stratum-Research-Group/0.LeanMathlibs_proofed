import Foliation.Curves.Local.Derivations.HenselisationNormalForm
import Foliation.Curves.Local.Derivations.LocalDerivationStatements
import Foliation.Curves.Local.Derivations.MvPowerSeriesHenselian
import Foliation.Curves.Local.Derivations.PowerSeriesApproximation

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations.HenselizationInPolynomialRegularLocal

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] [IsUltrametricDist Ω]
variable {κ : IntermediateField k Ω} {n : ℕ} {z : Fin n → Ω}

variable (κ z) in

noncomputable def adjoinVars : Subalgebra k Ω :=
  ((MvPolynomial.aeval z : MvPolynomial (Fin n) κ →ₐ[κ] Ω).restrictScalars k).range

theorem aeval_mem_adjoinVars (Q : MvPolynomial (Fin n) κ) : MvPolynomial.aeval z Q ∈ adjoinVars κ z := ⟨Q, rfl⟩

theorem mem_adjoinVars {x : Ω} : x ∈ adjoinVars κ z ↔ ∃ Q : MvPolynomial (Fin n) κ, MvPolynomial.aeval z Q = x :=
  Iff.rfl

theorem norm_le_one_of_norm_sub_lt_one {x c : Ω} (h : ‖x - c‖ < 1) (hc : ‖c‖ ≤ 1) : ‖x‖ ≤ 1 := by
  have := IsUltrametricDist.norm_add_le_max (x - c) c
  rw [sub_add_cancel] at this
  exact this.trans (max_le h.le hc)

theorem norm_eq_one_of_norm_sub_lt_one {x c : Ω} (h : ‖x - c‖ < 1) (hc : ‖c‖ = 1) : ‖x‖ = 1 := by
  refine le_antisymm (norm_le_one_of_norm_sub_lt_one h hc.le) ?_
  by_contra hlt
  push Not at hlt
  have := IsUltrametricDist.norm_add_le_max (c - x) x
  rw [sub_add_cancel, hc, ← norm_neg, neg_sub] at this
  exact absurd this (not_le.2 (max_lt h hlt))

section Norm
variable (hκ : ∀ c ∈ κ, c ≠ 0 → ‖c‖ = 1) (hz : ∀ i, ‖z i‖ < 1)
include hκ

theorem norm_coe_le_one (c : κ) : ‖(c : Ω)‖ ≤ 1 := by
  by_cases h : (c : Ω) = 0
  · rw [h, norm_zero]; exact zero_le_one
  · exact (hκ c c.2 h).le

include hz

theorem norm_aeval_sub_constantCoeff_lt_one (Q : MvPolynomial (Fin n) κ) :
    ‖MvPolynomial.aeval z Q - ((MvPolynomial.constantCoeff Q : κ) : Ω)‖ < 1 := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : MvPolynomial.aeval z (p + q) - ((MvPolynomial.constantCoeff (p + q) : κ) : Ω) =
        (MvPolynomial.aeval z p - ((MvPolynomial.constantCoeff p : κ) : Ω)) +
        (MvPolynomial.aeval z q - ((MvPolynomial.constantCoeff q : κ) : Ω)) := by
      simp only [_root_.map_add, IntermediateField.coe_add]; ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hp hq)
  | mul_X p i hp =>
    have hp1 : ‖MvPolynomial.aeval z p‖ ≤ 1 := norm_le_one_of_norm_sub_lt_one hp (norm_coe_le_one hκ _)
    simp only [_root_.map_mul, MvPolynomial.aeval_X, MvPolynomial.constantCoeff_X, mul_zero,
      ZeroMemClass.coe_zero, sub_zero, norm_mul]
    calc ‖MvPolynomial.aeval z p‖ * ‖z i‖ ≤ 1 * ‖z i‖ :=
          mul_le_mul_of_nonneg_right hp1 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hz i

theorem norm_aeval_le_one (Q : MvPolynomial (Fin n) κ) : ‖MvPolynomial.aeval z Q‖ ≤ 1 :=
  norm_le_one_of_norm_sub_lt_one (norm_aeval_sub_constantCoeff_lt_one hκ hz Q) (norm_coe_le_one hκ _)

theorem norm_aeval_lt_one_iff (Q : MvPolynomial (Fin n) κ) :
    ‖MvPolynomial.aeval z Q‖ < 1 ↔ MvPolynomial.constantCoeff Q = 0 := by
  constructor
  · intro h
    by_contra hc
    have hc' : ((MvPolynomial.constantCoeff Q : κ) : Ω) ≠ 0 := by
      intro e; exact hc (Subtype.ext e)
    have := norm_eq_one_of_norm_sub_lt_one (norm_aeval_sub_constantCoeff_lt_one hκ hz Q) (hκ _ (SetLike.coe_mem _) hc')
    rw [this] at h; exact lt_irrefl _ h
  · intro h
    have := norm_aeval_sub_constantCoeff_lt_one hκ hz Q
    rwa [h, ZeroMemClass.coe_zero, sub_zero] at this

theorem norm_le_one_of_mem_adjoinVars : ∀ s ∈ adjoinVars κ z, ‖s‖ ≤ 1 := by
  rintro _ ⟨Q, rfl⟩
  exact norm_aeval_le_one hκ hz Q

end Norm

theorem adjoinVars_subset_adjoin : (adjoinVars κ z : Set Ω) ⊆ Algebra.adjoin k ((κ : Set Ω) ∪ Set.range z) := by
  rintro _ ⟨Q, rfl⟩
  change MvPolynomial.aeval z Q ∈ _
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C]
    exact Algebra.subset_adjoin (Or.inl a.2)
  | add p q hp hq => rw [_root_.map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [_root_.map_mul, MvPolynomial.aeval_X]
    exact mul_mem hp (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))

theorem subset_adjoinVars : (κ : Set Ω) ∪ Set.range z ⊆ adjoinVars κ z := by
  rintro x (hx | ⟨i, rfl⟩)
  · exact ⟨MvPolynomial.C ⟨x, hx⟩, by simp⟩
  · exact ⟨MvPolynomial.X i, by simp⟩

theorem henselizationIn_adjoinVars : henselizationIn k (adjoinVars κ z : Set Ω) = henselizationIn k ((κ : Set Ω) ∪ Set.range z) := by
  apply le_antisymm
  · rw [← henselizationIn_adjoin ((κ : Set Ω) ∪ Set.range z)]
    exact henselizationIn_mono adjoinVars_subset_adjoin
  · exact henselizationIn_mono subset_adjoinVars

theorem constantCoeff_coe_mvPolynomial (Q : MvPolynomial (Fin n) κ) :
    MvPowerSeries.constantCoeff (Q : MvPowerSeries (Fin n) κ) = MvPolynomial.constantCoeff Q := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    MvPolynomial.constantCoeff_eq]

section Ind
variable (hind : AlgebraicIndependent κ z)
include hind

theorem injective_aeval : Function.Injective
    ((MvPolynomial.aeval z : MvPolynomial (Fin n) κ →ₐ[κ] Ω).restrictScalars k) := hind

noncomputable def mvPolynomialEquivAdjoinVars : MvPolynomial (Fin n) κ ≃ₐ[k] adjoinVars κ z :=
  AlgEquiv.ofInjective _ (injective_aeval hind)

theorem mvPolynomialEquivAdjoinVars_apply (Q : MvPolynomial (Fin n) κ) :
    mvPolynomialEquivAdjoinVars hind Q = ⟨MvPolynomial.aeval z Q, aeval_mem_adjoinVars Q⟩ := rfl

theorem isIntegrallyClosed_adjoinVars : IsIntegrallyClosed (adjoinVars κ z) := by
  have : IsIntegrallyClosed (MvPolynomial (Fin n) κ) :=
    UniqueFactorizationMonoid.instIsIntegrallyClosed
  exact IsIntegrallyClosed.of_equiv (mvPolynomialEquivAdjoinVars hind).toRingEquiv

noncomputable def toMvPowerSeries : adjoinVars κ z →ₐ[k] MvPowerSeries (Fin n) κ :=
  ((MvPolynomial.coeToMvPowerSeries.algHom κ).restrictScalars k).comp (mvPolynomialEquivAdjoinVars hind).symm.toAlgHom

theorem toMvPowerSeries_aeval (Q : MvPolynomial (Fin n) κ) :
    toMvPowerSeries hind ⟨MvPolynomial.aeval z Q, aeval_mem_adjoinVars Q⟩ = (Q : MvPowerSeries (Fin n) κ) := by
  rw [← mvPolynomialEquivAdjoinVars_apply hind Q]
  simp only [toMvPowerSeries, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply, AlgHom.coe_restrictScalars']
  ext m
  simp [MvPolynomial.coeToMvPowerSeries.algHom_apply]

theorem toMvPowerSeries_isLocal (hκ : ∀ c ∈ κ, c ≠ 0 → ‖c‖ = 1) (hz : ∀ i, ‖z i‖ < 1) (s : adjoinVars κ z) :
    (‖(s : Ω)‖ < 1 → toMvPowerSeries hind s ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) κ)) ∧
      (‖(s : Ω)‖ = 1 → IsUnit (toMvPowerSeries hind s)) := by
  obtain ⟨_, Q, rfl⟩ := s
  show (‖MvPolynomial.aeval z Q‖ < 1 → toMvPowerSeries hind ⟨MvPolynomial.aeval z Q, aeval_mem_adjoinVars Q⟩ ∈
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) κ)) ∧
    (‖MvPolynomial.aeval z Q‖ = 1 → IsUnit (toMvPowerSeries hind ⟨MvPolynomial.aeval z Q, aeval_mem_adjoinVars Q⟩))
  rw [toMvPowerSeries_aeval hind Q, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_coe_mvPolynomial, isUnit_iff_ne_zero]
  refine ⟨fun h => not_not.2 ((norm_aeval_lt_one_iff hκ hz Q).1 h), fun h hc => ?_⟩
  rw [← norm_aeval_lt_one_iff hκ hz Q, h] at hc
  exact lt_irrefl _ hc

end Ind

end Foliation.Curves.Local.Derivations.HenselizationInPolynomialRegularLocal
