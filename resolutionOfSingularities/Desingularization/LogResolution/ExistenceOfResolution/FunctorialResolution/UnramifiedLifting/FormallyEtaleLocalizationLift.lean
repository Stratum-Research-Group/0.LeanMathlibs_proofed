import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.FormallyEtaleEvaluationLift
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.GlobalSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRingFiniteness
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.FormallyEtaleLocalizationLift
open MvPolynomial

universe u

section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (j : Fin R ⊕ Fin 2) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R := Ideal.Quotient.mk _ (X j)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial_symm_C (k : Fin 2) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial.{u} p R).symm (C (Ideal.Quotient.mk _ (X k))) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k) := by
  rw [RingEquiv.symm_apply_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial_inr]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial_symm_X (i : Fin R) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial.{u} p R).symm (X i) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inl i) := by
  rw [RingEquiv.symm_apply_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial_inl]

set_option backward.isDefEq.respectTransparency false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.exists_formallyEtale_localization_lift {A : Type u} [CommRing A] (ψa : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* A) (hψ : ψa.Etale)
    (J q : Ideal A) [q.IsPrime] (hJ : J ≤ q) (β0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* A ⧸ J) (hβ : β0.FormallyUnramified)
    (hβT : ∀ k, β0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k)) = Ideal.Quotient.mk J (ψa (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k)))) :
    ∃ (f a b : Fin R → A) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* Localization.AtPrime q),
      (∀ i, Ideal.Quotient.mk J (f i) = β0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inl i))) ∧ (∀ i, a i ∈ J) ∧ (∀ i, b i ∉ q) ∧
      χ.FormallyEtale ∧
      (∀ i, χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inl i)) * algebraMap A _ (b i) =
        algebraMap A _ (f i) * algebraMap A _ (b i) + algebraMap A _ (a i)) ∧
      (∀ k, χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k)) = algebraMap A _ (ψa (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k)))) := by
  classical
  let ε := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial.{u} p R
  let εs : MvPolynomial (Fin R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing.{u} p) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R := ε.symm
  letI : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing.{u} p) A := (ψa.comp (εs.comp C)).toAlgebra
  let ψ : MvPolynomial (Fin R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing.{u} p) →ₐ[_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing.{u} p] A :=
    { ψa.comp εs with commutes' := fun _ => rfl }
  have h1 : @RingHom.Etale (MvPolynomial (Fin R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing.{u} p)) A _ _ (ψa.comp εs) := by
    have := RingHom.Etale.respectsIso.2 (R := MvPolynomial (Fin R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing.{u} p)) (S := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R)
      (T := A) ψa (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial.{u} p R).symm hψ
    exact this
  have hψf : (ψ : MvPolynomial (Fin R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing.{u} p) →+* A).FormallyEtale :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.Etale.formallyEtale (S := MvPolynomial (Fin R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing.{u} p)) (T := A) h1
  choose f hf using fun i => Ideal.Quotient.mk_surjective (β0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inl i)))
  have hCq : ∀ r : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing.{u} p, β0 (εs (C r)) = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing.{u} p) (A ⧸ J) r := by
    intro r
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeBaseRing_ringHom_ext (S := A ⧸ J) (β0.comp (εs.comp C)) (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing.{u} p) (A ⧸ J))
      (fun k => by
        change β0 (ε.symm (C _)) = Ideal.Quotient.mk J (ψa (ε.symm (C _)))
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial_symm_C, hβT])
    exact RingHom.congr_fun this r
  let β : MvPolynomial (Fin R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing.{u} p) →ₐ[_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing.{u} p] A ⧸ J :=
    { β0.comp εs with commutes' := hCq }
  have hβ' : @RingHom.FormallyUnramified (MvPolynomial (Fin R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing.{u} p)) (A ⧸ J) _ _
      (β0.comp εs) := by
    have := RingHom.FormallyUnramified.respectsIso.2 (R := MvPolynomial (Fin R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing.{u} p))
      (S := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R) (T := A ⧸ J) β0 ε.symm hβ
    exact this
  have hβX : ∀ i, β (X i) = Ideal.Quotient.mk J (f i) := fun i => by
    change β0 (ε.symm (X i)) = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial_symm_X, hf]
  obtain ⟨y, hy, hyet⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.exists_formallyEtale_aeval_lift (L := Localization.AtPrime q) q ψ hψf J hJ f β hβ' hβX
  choose xx hxx using fun i =>
    (IsLocalization.mem_map_algebraMap_iff q.primeCompl (Localization.AtPrime q)).mp (hy i)
  let χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* Localization.AtPrime q :=
    ((aeval y : MvPolynomial (Fin R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing.{u} p) →ₐ[_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing.{u} p] Localization.AtPrime q) :
      MvPolynomial (Fin R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing.{u} p) →+* Localization.AtPrime q).comp (ε : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* _)
  refine ⟨f, fun i => (xx i).1, fun i => (xx i).2, χ, hf, fun i => (xx i).1.2, fun i => (xx i).2.2,
    ?_, fun i => ?_, fun k => ?_⟩
  · exact RingHom.FormallyEtale.comp (R := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R) (S := MvPolynomial (Fin R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing.{u} p))
      (T := Localization.AtPrime q) (by
        have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.formallyEtale_ringEquiv (S := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R) (T := MvPolynomial (Fin R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing.{u} p))
          (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial.{u} p R)
        exact this) hyet
  · have h := hxx i
    have hχ : χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inl i)) = y i := by
      change aeval y (ε (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inl i))) = y i
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial_inl, aeval_X]
    rw [hχ]
    linear_combination h
  · change aeval y (ε (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k))) = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial_inr, aeval_C, IsScalarTower.algebraMap_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing.{u} p) A (Localization.AtPrime q)]
    congr 1
    change ψa (ε.symm (C _)) = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial_symm_C]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.FormallyEtaleLocalizationLift
