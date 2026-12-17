import Foliation.AllRanks.Global.Stages.StandardEtaleStepMoveToAdjoined

noncomputable section

universe u v w

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages MvPolynomial

section g0d

variable {A₂ : Type v} [CommRing A₂] {ρ n : ℕ} {δ₂ : Fin ρ → IntDerivation A₂} {cT₂ : Fin ρ → Fin ρ → Fin ρ → A₂}
  {Cr : Type v} [CommRing Cr] (evC : MvPolynomial (Fin n) A₂ →+* Cr) (hsurj : Function.Surjective evC)
  {S : Type v} [CommRing S] [Algebra Cr S] [Algebra A₂ S]
  (P : StandardEtalePresentation Cr S) {T : Type u} [CommRing T] (κ : S →+* T)
  (hA : ∀ a, algebraMap A₂ S a = standardEtaleEvalBase (S := S) evC (C a))
  {h gt : Polynomial (MvPolynomial (Fin n) A₂)} (hh : h.map evC = P.f) (hg : gt.map evC = P.g)

include hsurj in
theorem isBaseChangeMove_standardEtaleAwayLocalized_standardEtaleAdjoined : IsBaseChangeMove (standardEtaleAwayLocalizedPointedDatum δ₂ cT₂ evC P κ hh hg) (standardEtaleAdjoinedPointedDatum δ₂ cT₂ evC P κ hA hh hg) := by
  refine isBaseChangeMove_of_compatible_hom (D := standardEtaleAwayLocalizedPointedDatum δ₂ cT₂ evC P κ hh hg) (D' := standardEtaleAdjoinedPointedDatum δ₂ cT₂ evC P κ hA hh hg) (standardEtaleLocalizedToAdjoined h gt) rfl
    ?_ ?_ ?_ rfl
  · intro (i : Fin (ρ + n + 1)) f
    show extendDerivationFormallyEtale (T := Localization.Away (standardEtaleDenominator h gt)) (canonicalPresentationAction δ₂ (Fin.cast (Nat.add_assoc ρ n 1) i)) (standardEtaleLocalizedToAdjoined h gt f) =
      standardEtaleLocalizedToAdjoined h gt (extendDerivationFormallyEtale (T := Localization.Away (algebraMap _ (AwayDerivative h) gt))
        (standardEtaleAwayAction δ₂ cT₂ (RingHom.ker evC) h i) f)
    refine derivation_comp_eq_of_eq_on_base_localization (Submonoid.powers (algebraMap _ (AwayDerivative h) gt)) (standardEtaleLocalizedToAdjoined h gt) _ _ (fun y => ?_) f
    rw [standardEtaleLocalizedToAdjoined_algebraMap, extendDerivationFormallyEtale_algebraMap, standardEtaleLocalizedToAdjoined_algebraMap]
    refine derivation_comp_eq_of_eq_on_base_localization (Submonoid.powers (Polynomial.derivative h)) (standardEtaleAwayToAdjoined h gt) _ _ (fun p => ?_) y
    rw [standardEtaleAwayToAdjoined_algebraMap, extendDerivationFormallyEtale_algebraMap, standardEtaleAwayAction, extendDerivationFormallyEtale_algebraMap, standardEtaleAwayToAdjoined_algebraMap]
    congr 1
    exact derivation_adjoinLastVar (cT := cT₂) (isPresentationAction_canonicalPresentationAction (n := n) δ₂) (isPresentationAction_canonicalPresentationAction (n := n + 1) δ₂)
      (fun _ : Fin n => (0 : A₂)) 0 (Nat.add_assoc ρ n 1) i p
  · show RingHom.ker (localizedPresentationEval (standardEtaleAdjoinedPoint evC P) (standardEtaleDenominator h gt) (isUnit_aeval_standardEtaleAdjoinedPoint_standardEtaleDenominator evC P hA hh hg)) = _
    exact (ker_eval_eq_standardEtaleAdjoinedRelIdeal_and_surjective evC hsurj P hA hh hg _).1
  · show (κ.comp (localizedPresentationEval (standardEtaleAdjoinedPoint evC P) (standardEtaleDenominator h gt) (isUnit_aeval_standardEtaleAdjoinedPoint_standardEtaleDenominator evC P hA hh hg))).comp (standardEtaleLocalizedToAdjoined h gt) =
      IsLocalization.Away.lift (algebraMap _ (AwayDerivative h) gt) (isUnit_standardEtaleAwayPointedDatum_lift_g δ₂ cT₂ evC P κ hh hg)
    rw [RingHom.comp_assoc, localizedPresentationEval_comp_standardEtaleLocalizedToAdjoined evC P hA hh hg]
    apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap _ (AwayDerivative h) gt))
    refine RingHom.ext fun y => ?_
    simp only [RingHom.comp_apply, IsLocalization.Away.lift_eq]
    erw [IsLocalization.Away.lift_eq]
    rfl

include hsurj in
theorem zigzag_mvPolynomialKer_standardEtaleAdjoined (hN : IsNoetherianRing A₂) (hrat : ∀ k : ℕ, k ≠ 0 → IsUnit (k : A₂))
    (hbrk : ∀ a a' x, δ₂ a (δ₂ a' x) - δ₂ a' (δ₂ a x) = ∑ c, cT₂ a a' c * δ₂ c x) :
    MoveZigzag (mvPolynomialKerPointedDatum δ₂ cT₂ evC κ) (standardEtaleAdjoinedPointedDatum δ₂ cT₂ evC P κ hA hh hg) :=
  MoveZigzag.head (mvPolynomialKerPointedDatum_ok evC κ hN hrat hbrk) (Or.inl (isBaseChangeMove_mvPolynomialKer_standardEtaleQuotient evC P κ hh))
    (MoveZigzag.head (standardEtaleQuotientPointedDatum_ok evC P κ hN hrat hbrk hh) (Or.inr (Or.inr (Or.inr (isRestrictionMove_standardEtaleAway_standardEtaleQuotient evC P κ hN hrat hbrk hh))))
      (MoveZigzag.head (standardEtaleAwayPointedDatum_ok evC P κ hN hrat hbrk hh) (Or.inl (isBaseChangeMove_pDatumLocalization _ _ _))
        (zigzag_of_isMove (ok_pDatumLocalization (standardEtaleAwayPointedDatum_ok evC P κ hN hrat hbrk hh) _ _) (localizedPresentationPointedDatum_ok κ hN hrat hbrk _ _ _)
          (Or.inl (isBaseChangeMove_standardEtaleAwayLocalized_standardEtaleAdjoined evC hsurj P κ hA hh hg)))))

end g0d

end Foliation.AllRanks.Global.Stages

end
