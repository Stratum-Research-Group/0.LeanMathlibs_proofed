import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.Derivations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.PrimeQuotients
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.NodeRelation
open IsLocalRing

universe u

section
section

variable (p : ℕ) [Fact p.Prime] (R : ℕ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.pderiv_mem_sq_mk_eq_zero (Q : Ideal (MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) [Q.IsPrime] (i : Fin R ⊕ Fin 2) (y : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) (hy : y ∈ Q ^ 2) :
    Ideal.Quotient.mk Q (MvPolynomial.pderiv i y) = 0 := by
  rw [pow_two] at hy
  refine Submodule.mul_induction_on hy ?_ ?_
  · intro a ha b hb
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.mk_pderiv_mul, Ideal.Quotient.eq_zero_iff_mem.2 ha, Ideal.Quotient.eq_zero_iff_mem.2 hb]; ring
  · intro a b ha hb; rw [map_add, map_add, ha, hb, add_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.pderiv_T_nodeRelation : MvPolynomial.pderiv (Sum.inr 0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R) = MvPolynomial.X (Sum.inr 1) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation, MvPolynomial.pderiv_X]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.pderiv_u_nodeRelation : MvPolynomial.pderiv (Sum.inr 1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R) = MvPolynomial.X (Sum.inr 0) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation, MvPolynomial.pderiv_X]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.pderiv_T_self : MvPolynomial.pderiv (Sum.inr 0) (MvPolynomial.X (Sum.inr 0) : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) = 1 := by
  simp [MvPolynomial.pderiv_X]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.const_prime_eq_mul_sub_nodeRelation : (MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) =
    MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 1) - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.nodeRelation_not_mem_maximalIdeal_sq (Q : Ideal (MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) [Q.IsPrime] (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R ∈ Q) :
    algebraMap (MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) (Localization.AtPrime Q) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R) ∉ maximalIdeal (Localization.AtPrime Q) ^ 2 := by
  have hbot : ∀ (i : Fin R ⊕ Fin 2) (j : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)), j ∈ (⊥ : Ideal (MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) → Ideal.Quotient.mk Q (MvPolynomial.pderiv i j) = 0 := by
    intro i j hj; rw [Ideal.mem_bot] at hj; subst hj; simp
  have hadd : ∀ (i : Fin R ⊕ Fin 2) (a b : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)), Ideal.Quotient.mk Q (MvPolynomial.pderiv i (a + b)) =
      Ideal.Quotient.mk Q (MvPolynomial.pderiv i a) + Ideal.Quotient.mk Q (MvPolynomial.pderiv i b) := by
    intro i a b; rw [map_add, map_add]
  by_cases hT : (MvPolynomial.X (Sum.inr 0) : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) ∈ Q
  · by_cases hU : (MvPolynomial.X (Sum.inr 1) : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) ∈ Q
    · intro h
      have hp : (MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) ∈ Q := by
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.const_prime_eq_mul_sub_nodeRelation]; exact sub_mem (Ideal.mul_mem_right _ _ hT) hg
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.const_prime_not_mem_maximalIdeal_sq p Q hp
      rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow] at h ⊢
      obtain ⟨s, hs, hsg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.exists_not_mem_mul_mem_of_mem_map Q h
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.mem_map_of_mul_mem_of_not_mem Q hs
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.const_prime_eq_mul_sub_nodeRelation, mul_sub]
      exact sub_mem (Ideal.mul_mem_left _ _ (by rw [pow_two]; exact Ideal.mul_mem_mul hT hU)) hsg
    · set δ : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) → MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ⧸ Q :=
        fun a => Ideal.Quotient.mk Q (MvPolynomial.pderiv (Sum.inr 0) a) with hδ
      have hne : δ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R) ≠ 0 := by
        simp only [hδ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.pderiv_T_nodeRelation]; exact fun h => hU (Ideal.Quotient.eq_zero_iff_mem.1 h)
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.not_mem_maximalIdeal_sq_sup_of_derivation Q δ (hadd (Sum.inr 0)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.mk_pderiv_mul Q (Sum.inr 0)) ⊥ (hbot (Sum.inr 0)) hg hne
      rwa [Ideal.map_bot, sup_bot_eq] at this
  · set δ : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) → MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ⧸ Q :=
      fun a => Ideal.Quotient.mk Q (MvPolynomial.pderiv (Sum.inr 1) a) with hδ
    have hne : δ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R) ≠ 0 := by
      simp only [hδ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.pderiv_u_nodeRelation]; exact fun h => hT (Ideal.Quotient.eq_zero_iff_mem.1 h)
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.not_mem_maximalIdeal_sq_sup_of_derivation Q δ (hadd (Sum.inr 1)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.mk_pderiv_mul Q (Sum.inr 1)) ⊥ (hbot (Sum.inr 1)) hg hne
    rwa [Ideal.map_bot, sup_bot_eq] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.uniformizer_not_mem_maximalIdeal_sq_sup_span_nodeRelation (Q : Ideal (MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) [Q.IsPrime] (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R ∈ Q)
    (hT : (MvPolynomial.X (Sum.inr 0) : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) ∈ Q) :
    algebraMap (MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) (Localization.AtPrime Q) (MvPolynomial.X (Sum.inr 0)) ∉
      maximalIdeal (Localization.AtPrime Q) ^ 2 ⊔
        (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R}).map (algebraMap (MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) (Localization.AtPrime Q)) := by
  set δ : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) → MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ⧸ Q := fun a => Ideal.Quotient.mk Q (MvPolynomial.pderiv (Sum.inr 0) a) with hδ
  have hδg : δ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R) = Ideal.Quotient.mk Q (MvPolynomial.X (Sum.inr 1)) := by
    simp only [hδ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.pderiv_T_nodeRelation]
  have hδmul : ∀ a b, δ (a * b) = Ideal.Quotient.mk Q a * δ b + Ideal.Quotient.mk Q b * δ a :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.mk_pderiv_mul Q _
  have hgQ : Ideal.Quotient.mk Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hg
  have hTQ : Ideal.Quotient.mk Q (MvPolynomial.X (Sum.inr 0) : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hT
  have hδT : δ (MvPolynomial.X (Sum.inr 0)) = 1 := by simp only [hδ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.pderiv_T_self, map_one]
  by_cases hU : (MvPolynomial.X (Sum.inr 1) : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) ∈ Q
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.not_mem_maximalIdeal_sq_sup_of_derivation Q δ (fun a b => by simp only [hδ, map_add]) hδmul _ ?_ hT (by rw [hδT]; exact one_ne_zero)
    intro j hj
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hj
    rw [hδmul, hδg, hgQ, Ideal.Quotient.eq_zero_iff_mem.2 hU]; ring
  · intro h
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.maximalIdeal_sq_sup_map_eq] at h
    obtain ⟨s, hs, hsT⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.exists_not_mem_mul_mem_of_mem_map Q h
    obtain ⟨q, hq, b, hb, hqb⟩ := Submodule.mem_sup.1 hsT
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    have hδq : δ q = 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.pderiv_mem_sq_mk_eq_zero p R Q _ q hq
    have key : Ideal.Quotient.mk Q s = Ideal.Quotient.mk Q a * Ideal.Quotient.mk Q (MvPolynomial.X (Sum.inr 1)) := by
      have e := congrArg δ hqb
      rw [hδmul, hδT, hTQ, zero_mul, add_zero, mul_one, (show δ (q + a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R) = δ q + δ (a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R)
        by simp only [hδ, map_add]), hδq, zero_add, hδmul, hδg, hgQ, zero_mul, add_zero] at e
      exact e.symm
    have haU : a * MvPolynomial.X (Sum.inr 1) - s ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, key, sub_self]
    have ha : a ∉ Q := by
      intro ha
      apply hs
      rw [← Ideal.Quotient.eq_zero_iff_mem, key, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_mul]
    have hp : (MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) ∈ Q := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.const_prime_eq_mul_sub_nodeRelation]; exact sub_mem (Ideal.mul_mem_right _ _ hT) hg
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.const_prime_not_mem_maximalIdeal_sq p Q hp
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.mem_map_of_mul_mem_of_not_mem Q ha
    have e2 : a * MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) =
        q + MvPolynomial.X (Sum.inr 0) * (a * MvPolynomial.X (Sum.inr 1) - s) := by
      have : s * MvPolynomial.X (Sum.inr 0) = q + a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R := hqb.symm
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation] at this
      linear_combination this
    rw [e2]
    exact add_mem hq (by rw [pow_two]; exact Ideal.mul_mem_mul hT haU)

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.NodeRelation
