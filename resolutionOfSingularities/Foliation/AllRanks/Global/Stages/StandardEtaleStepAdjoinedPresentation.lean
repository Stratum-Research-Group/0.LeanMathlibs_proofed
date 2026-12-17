import Foliation.AllRanks.Global.Stages.StandardEtaleStepNodes

noncomputable section

universe u v w

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages MvPolynomial

section g0

variable {A₂ : Type v} [CommRing A₂] {ρ n : ℕ} (δ₂ : Fin ρ → IntDerivation A₂) (cT₂ : Fin ρ → Fin ρ → Fin ρ → A₂)
  {Cr : Type v} [CommRing Cr] (evC : MvPolynomial (Fin n) A₂ →+* Cr)
  {S : Type v} [CommRing S] [Algebra Cr S] [Algebra A₂ S]
  (P : StandardEtalePresentation Cr S) {T : Type u} [CommRing T] (κ : S →+* T)
  (hA : ∀ a, algebraMap A₂ S a = standardEtaleEvalBase (S := S) evC (C a))
  {h gt : Polynomial (MvPolynomial (Fin n) A₂)} (hh : h.map evC = P.f) (hg : gt.map evC = P.g)

def standardEtaleAdjoinedPoint : Fin (n + 1) → S := Fin.snoc (fun j => standardEtaleEvalBase (S := S) evC (X j)) P.x

def standardEtaleDenominator (h gt : Polynomial (MvPolynomial (Fin n) A₂)) : MvPolynomial (Fin (n + 1)) A₂ :=
  adjoinLastVar A₂ n (Polynomial.derivative h * gt)

include hA in
theorem aeval_standardEtaleEvalBase_X (a : MvPolynomial (Fin n) A₂) : aeval (fun j => standardEtaleEvalBase (S := S) evC (X j)) a = standardEtaleEvalBase (S := S) evC a := by
  induction a using MvPolynomial.induction_on with
  | C c => rw [aeval_C, hA]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, hp, aeval_X]

include hA in
theorem aeval_standardEtaleAdjoinedPoint_adjoinLastVar (q : Polynomial (MvPolynomial (Fin n) A₂)) :
    aeval (standardEtaleAdjoinedPoint evC P) (adjoinLastVar A₂ n q) = standardEtaleEvalPolynomial evC P q := by
  have hc : (standardEtaleAdjoinedPoint evC P) ∘ Fin.castSucc = fun j => standardEtaleEvalBase (S := S) evC (X j) :=
    _root_.funext fun j => by simp [standardEtaleAdjoinedPoint]
  have e : (aeval (standardEtaleAdjoinedPoint evC P)).toRingHom.comp (adjoinLastVar A₂ n) = standardEtaleEvalPolynomial evC P := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, adjoinLastVar_C]
      show aeval (standardEtaleAdjoinedPoint evC P) (rename Fin.castSucc a) = _
      rw [aeval_rename, hc, aeval_standardEtaleEvalBase_X evC hA, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    · rw [RingHom.comp_apply, adjoinLastVar_X]
      show aeval (standardEtaleAdjoinedPoint evC P) (X (Fin.last n)) = _
      rw [aeval_X, standardEtaleAdjoinedPoint, Fin.snoc_last, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  exact RingHom.congr_fun e q

include hA hh hg in
theorem isUnit_aeval_standardEtaleAdjoinedPoint_standardEtaleDenominator : IsUnit (aeval (standardEtaleAdjoinedPoint evC P) (standardEtaleDenominator h gt)) := by
  rw [standardEtaleDenominator, aeval_standardEtaleAdjoinedPoint_adjoinLastVar evC P hA, map_mul]
  exact (isUnit_standardEtaleEvalPolynomial_derivative evC P hh).mul (isUnit_standardEtaleEvalPolynomial_of_map_eq_g evC P hg)

def standardEtaleAdjoinedPointedDatum : PointedDatum.{u, v} T :=
  localizedPresentationPointedDatum δ₂ cT₂ κ (n + 1) (standardEtaleAdjoinedPoint evC P) (standardEtaleDenominator h gt) (isUnit_aeval_standardEtaleAdjoinedPoint_standardEtaleDenominator evC P hA hh hg)

theorem isUnit_derivative_and_g_away_standardEtaleDenominator :
    IsUnit (algebraMap _ (Localization.Away (standardEtaleDenominator h gt)) (adjoinLastVar A₂ n (Polynomial.derivative h))) ∧
    IsUnit (algebraMap _ (Localization.Away (standardEtaleDenominator h gt)) (adjoinLastVar A₂ n gt)) := by
  have hs := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (standardEtaleDenominator h gt)) (standardEtaleDenominator h gt)
  have e : algebraMap _ (Localization.Away (standardEtaleDenominator h gt)) (standardEtaleDenominator h gt) =
      algebraMap _ (Localization.Away (standardEtaleDenominator h gt)) (adjoinLastVar A₂ n (Polynomial.derivative h)) *
        algebraMap _ (Localization.Away (standardEtaleDenominator h gt)) (adjoinLastVar A₂ n gt) := by
    rw [← map_mul, ← map_mul]; rfl
  rw [e] at hs
  exact ⟨isUnit_of_mul_isUnit_left hs, isUnit_of_mul_isUnit_right hs⟩

def standardEtaleAwayToAdjoined (h gt : Polynomial (MvPolynomial (Fin n) A₂)) : AwayDerivative h →+* Localization.Away (standardEtaleDenominator h gt) :=
  IsLocalization.Away.lift (Polynomial.derivative h)
    (g := (algebraMap _ (Localization.Away (standardEtaleDenominator h gt))).comp (adjoinLastVar A₂ n)) (isUnit_derivative_and_g_away_standardEtaleDenominator (h := h) (gt := gt)).1

theorem standardEtaleAwayToAdjoined_algebraMap (p : Polynomial (MvPolynomial (Fin n) A₂)) :
    standardEtaleAwayToAdjoined h gt (algebraMap _ (AwayDerivative h) p) = algebraMap _ (Localization.Away (standardEtaleDenominator h gt)) (adjoinLastVar A₂ n p) :=
  IsLocalization.Away.lift_eq _ _ _

end g0

end Foliation.AllRanks.Global.Stages

end
