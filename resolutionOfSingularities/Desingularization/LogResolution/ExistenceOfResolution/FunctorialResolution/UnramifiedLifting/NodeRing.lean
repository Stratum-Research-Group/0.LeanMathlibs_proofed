import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing
open MvPolynomial

universe u

section

variable (p : ℕ) [Fact p.Prime] (R : ℕ)

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing : Type u :=
  MvPolynomial (Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ⧸ Ideal.span {X 0 * X 1 - C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)}

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing : Type u :=
  MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ⧸
    Ideal.span {X (Sum.inr 0) * X (Sum.inr 1) - C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.map_span_node_relation_eq :
    Ideal.map (C : MvPolynomial (Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) →+* MvPolynomial (Fin R) (MvPolynomial (Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))
      (Ideal.span {X 0 * X 1 - C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)}) =
      Ideal.map ((sumRingEquiv (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (Fin R) (Fin 2) :
          MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) →+* MvPolynomial (Fin R) (MvPolynomial (Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))))
        (Ideal.span {X (Sum.inr 0) * X (Sum.inr 1) - C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)}) := by
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
  congr 2
  simp [sumRingEquiv_X_inr]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R ≃+* MvPolynomial (Fin R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing.{u} p) :=
  (Ideal.quotientEquiv _ _ (sumRingEquiv (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (Fin R) (Fin 2)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.map_span_node_relation_eq p R)).trans
    (quotientEquivQuotientMvPolynomial (σ := Fin R) _).symm.toRingEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial_inl (i : Fin R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial p R (Ideal.Quotient.mk _ (X (Sum.inl i))) = X i := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial, RingEquiv.trans_apply, Ideal.quotientEquiv_apply, sumRingEquiv_X_inl]
  rw [AlgEquiv.coe_ringEquiv, AlgEquiv.symm_apply_eq]
  simp [quotientEquivQuotientMvPolynomial]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial_inr (k : Fin 2) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial p R (Ideal.Quotient.mk _ (X (Sum.inr k))) = C (Ideal.Quotient.mk _ (X k)) := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial, RingEquiv.trans_apply, Ideal.quotientEquiv_apply, sumRingEquiv_X_inr]
  rw [AlgEquiv.coe_ringEquiv, AlgEquiv.symm_apply_eq]
  simp [quotientEquivQuotientMvPolynomial]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing
