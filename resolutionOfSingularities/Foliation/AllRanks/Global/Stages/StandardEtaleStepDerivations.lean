import Foliation.AllRanks.Global.Stages.DerivationQuotientDescent

noncomputable section

universe u v w

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages MvPolynomial

section eside

variable {A₂ : Type v} [CommRing A₂] {ρ n : ℕ} (δ₂ : Fin ρ → IntDerivation A₂) (cT₂ : Fin ρ → Fin ρ → Fin ρ → A₂)

def mvPolynomialPresentationDatum (R : Ideal (MvPolynomial (Fin n) A₂)) : DerivationDatum (MvPolynomial (Fin n) A₂) :=
  ⟨ρ + n, canonicalPresentationAction δ₂, presentationStructureConst cT₂, R⟩

variable {δ₂ cT₂} in
theorem mvPolynomialPresentationDatum_isLieDatum (hN : IsNoetherianRing A₂) (hrat : ∀ k : ℕ, k ≠ 0 → IsUnit (k : A₂))
    (hbrk : ∀ a a' x, δ₂ a (δ₂ a' x) - δ₂ a' (δ₂ a x) = ∑ c, cT₂ a a' c * δ₂ c x)
    (R : Ideal (MvPolynomial (Fin n) A₂)) : (mvPolynomialPresentationDatum δ₂ cT₂ R).IsLieDatum := by
  refine ⟨inferInstance, ?_, Presentation.anchor_of_commutator _ (Presentation.presentationAction_commutator hbrk (isPresentationAction_canonicalPresentationAction δ₂))⟩
  intro k hk
  have := (hrat k hk).map (C : A₂ →+* MvPolynomial (Fin n) A₂)
  simpa using this

def standardEtaleAwayAction (R : Ideal (MvPolynomial (Fin n) A₂)) (h : Polynomial (MvPolynomial (Fin n) A₂)) :
    Fin (ρ + n + 1) → IntDerivation (AwayDerivative h) :=
  fun i => extendDerivationFormallyEtale ((polynomialDatum (mvPolynomialPresentationDatum δ₂ cT₂ R) 0).derivation i)

theorem standardEtaleAwayAction_last (R : Ideal (MvPolynomial (Fin n) A₂)) (h : Polynomial (MvPolynomial (Fin n) A₂))
    (p : Polynomial (MvPolynomial (Fin n) A₂)) :
    standardEtaleAwayAction δ₂ cT₂ R h (Fin.last (ρ + n)) (algebraMap _ (AwayDerivative h) p) =
      algebraMap _ (AwayDerivative h) (Polynomial.derivative p) := by
  rw [standardEtaleAwayAction, extendDerivationFormallyEtale_algebraMap]
  exact congrArg _ (polynomialDatum_derivation_last (mvPolynomialPresentationDatum δ₂ cT₂ R) 0 p)

theorem standardEtaleAwayAction_castSucc (R : Ideal (MvPolynomial (Fin n) A₂)) (h : Polynomial (MvPolynomial (Fin n) A₂))
    (i : Fin (ρ + n)) (p : Polynomial (MvPolynomial (Fin n) A₂)) :
    standardEtaleAwayAction δ₂ cT₂ R h i.castSucc (algebraMap _ (AwayDerivative h) p) =
      algebraMap _ (AwayDerivative h) (derivationCoeffwise (canonicalPresentationAction δ₂ i) p) := by
  rw [standardEtaleAwayAction, extendDerivationFormallyEtale_algebraMap]
  exact congrArg _ (polynomialDatum_derivation_castSucc (mvPolynomialPresentationDatum δ₂ cT₂ R) 0 i p)

def standardEtaleCorrectedDerivation (R : Ideal (MvPolynomial (Fin n) A₂)) (h : Polynomial (MvPolynomial (Fin n) A₂)) (i : Fin (ρ + n)) :
    IntDerivation (AwayDerivative h) :=
  Presentation.derivationOfLeibniz (fun y => standardEtaleAwayAction δ₂ cT₂ R h i.castSucc y -
      (standardEtaleAwayAction δ₂ cT₂ R h i.castSucc (algebraMap _ (AwayDerivative h) h) * invDerivative h) * standardEtaleAwayAction δ₂ cT₂ R h (Fin.last _) y)
    (fun a b => by simp only [map_add]; ring)
    (fun a b => by simp only [Derivation.leibniz, smul_eq_mul]; ring)

theorem standardEtaleCorrectedDerivation_apply (R : Ideal (MvPolynomial (Fin n) A₂)) (h : Polynomial (MvPolynomial (Fin n) A₂))
    (i : Fin (ρ + n)) (y : AwayDerivative h) :
    standardEtaleCorrectedDerivation δ₂ cT₂ R h i y = standardEtaleAwayAction δ₂ cT₂ R h i.castSucc y -
      (standardEtaleAwayAction δ₂ cT₂ R h i.castSucc (algebraMap _ (AwayDerivative h) h) * invDerivative h) * standardEtaleAwayAction δ₂ cT₂ R h (Fin.last _) y :=
  rfl

theorem standardEtaleCorrectedDerivation_algebraMap_eq_zero (R : Ideal (MvPolynomial (Fin n) A₂)) (h : Polynomial (MvPolynomial (Fin n) A₂)) (i : Fin (ρ + n)) :
    standardEtaleCorrectedDerivation δ₂ cT₂ R h i (algebraMap _ (AwayDerivative h) h) = 0 := by
  rw [standardEtaleCorrectedDerivation_apply, standardEtaleAwayAction_last, mul_assoc, invDerivative_mul, mul_one, sub_self]

def standardEtaleQuotientAction (R : Ideal (MvPolynomial (Fin n) A₂)) (h : Polynomial (MvPolynomial (Fin n) A₂)) (i : Fin (ρ + n)) :
    IntDerivation (StandardEtaleQuotient h) :=
  quotientDerivationOfMapsTo _ (standardEtaleCorrectedDerivation δ₂ cT₂ R h i) (derivation_mem_span_singleton_of_eq_zero _ _ (standardEtaleCorrectedDerivation_algebraMap_eq_zero δ₂ cT₂ R h i))

theorem mvPolynomialPresentationDatum_compatible_standardEtaleQuotientAction (R : Ideal (MvPolynomial (Fin n) A₂)) (h : Polynomial (MvPolynomial (Fin n) A₂)) :
    (mvPolynomialPresentationDatum δ₂ cT₂ R).CompatibleDerivations (algebraMap _ (StandardEtaleQuotient h)) (standardEtaleQuotientAction δ₂ cT₂ R h) := by
  intro (i : Fin (ρ + n)) m
  rw [algebraMap_etaleQuotient_eq h m, algebraMap_etaleQuotient_eq h]
  show quotientDerivationOfMapsTo _ _ _ (Ideal.Quotient.mk _ _) = _
  rw [quotientDerivationOfMapsTo_mk, standardEtaleCorrectedDerivation_apply, standardEtaleAwayAction_castSucc, standardEtaleAwayAction_last, Polynomial.derivative_C, map_zero, mul_zero, sub_zero,
    derivationCoeffwise_constant]
  rfl

end eside

end Foliation.AllRanks.Global.Stages

end
