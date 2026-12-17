import Foliation.AllRanks.Global.Stages.StandardEtaleStepDerivations

noncomputable section

universe u v w

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages MvPolynomial

section std

variable {A₂ : Type v} [CommRing A₂] {ρ n : ℕ} (δ₂ : Fin ρ → IntDerivation A₂) (cT₂ : Fin ρ → Fin ρ → Fin ρ → A₂)
  {Cr : Type v} [CommRing Cr] (evC : MvPolynomial (Fin n) A₂ →+* Cr)
  {S : Type v} [CommRing S] [Algebra Cr S] [Algebra A₂ S]
  (P : StandardEtalePresentation Cr S) {T : Type u} [CommRing T] (κ : S →+* T)

abbrev standardEtaleEvalBase : MvPolynomial (Fin n) A₂ →+* S := (algebraMap Cr S).comp evC

abbrev standardEtaleEvalPolynomial : Polynomial (MvPolynomial (Fin n) A₂) →+* S := Polynomial.eval₂RingHom (standardEtaleEvalBase evC) P.x

theorem standardEtaleEvalPolynomial_eq_aeval_map (q : Polynomial (MvPolynomial (Fin n) A₂)) :
    standardEtaleEvalPolynomial evC P q = Polynomial.aeval P.x (q.map evC) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rfl

variable {h gt : Polynomial (MvPolynomial (Fin n) A₂)}

theorem standardEtaleEvalPolynomial_eq_zero_of_map_eq_f (hh : h.map evC = P.f) : standardEtaleEvalPolynomial evC P h = 0 := by
  rw [standardEtaleEvalPolynomial_eq_aeval_map, hh]; exact P.hasMap.1

theorem isUnit_standardEtaleEvalPolynomial_derivative (hh : h.map evC = P.f) : IsUnit (standardEtaleEvalPolynomial evC P (Polynomial.derivative h)) := by
  rw [standardEtaleEvalPolynomial_eq_aeval_map, ← Polynomial.derivative_map, hh]; exact P.hasMap.isUnit_derivative_f

theorem isUnit_standardEtaleEvalPolynomial_of_map_eq_g (hg : gt.map evC = P.g) : IsUnit (standardEtaleEvalPolynomial evC P gt) := by
  rw [standardEtaleEvalPolynomial_eq_aeval_map, hg]; exact P.hasMap.2

def standardEtaleEvalAway (hh : h.map evC = P.f) : AwayDerivative h →+* S :=
  IsLocalization.Away.lift (Polynomial.derivative h) (g := standardEtaleEvalPolynomial evC P) (isUnit_standardEtaleEvalPolynomial_derivative evC P hh)

theorem standardEtaleEvalAway_algebraMap (hh : h.map evC = P.f) (p : Polynomial (MvPolynomial (Fin n) A₂)) :
    standardEtaleEvalAway evC P hh (algebraMap _ (AwayDerivative h) p) = standardEtaleEvalPolynomial evC P p :=
  IsLocalization.Away.lift_eq _ _ _

def standardEtaleEvalQuotient (hh : h.map evC = P.f) : StandardEtaleQuotient h →+* S :=
  Ideal.Quotient.lift _ (standardEtaleEvalAway evC P hh) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, standardEtaleEvalAway_algebraMap, standardEtaleEvalPolynomial_eq_zero_of_map_eq_f evC P hh, mul_zero])

theorem standardEtaleEvalQuotient_mk (hh : h.map evC = P.f) (y : AwayDerivative h) :
    standardEtaleEvalQuotient evC P hh (Ideal.Quotient.mk _ y) = standardEtaleEvalAway evC P hh y :=
  Ideal.Quotient.lift_mk _ _ _

def mvPolynomialKerPointedDatum : PointedDatum.{u, v} T :=
  ⟨MvPolynomial (Fin n) A₂, mvPolynomialPresentationDatum δ₂ cT₂ (RingHom.ker evC), n, κ.comp (standardEtaleEvalBase evC)⟩

def standardEtaleQuotientPointedDatum (hh : h.map evC = P.f) : PointedDatum.{u, v} T :=
  ⟨StandardEtaleQuotient h, (mvPolynomialPresentationDatum δ₂ cT₂ (RingHom.ker evC)).baseChange (algebraMap _ (StandardEtaleQuotient h)) (standardEtaleQuotientAction δ₂ cT₂ (RingHom.ker evC) h),
    n, κ.comp (standardEtaleEvalQuotient evC P hh)⟩

def standardEtaleAwayPointedDatum (hh : h.map evC = P.f) : PointedDatum.{u, v} T :=
  ⟨AwayDerivative h, standardEtaleDatum (mvPolynomialPresentationDatum δ₂ cT₂ (RingHom.ker evC)) h (standardEtaleAwayAction δ₂ cT₂ (RingHom.ker evC) h), n + 1,
    κ.comp (standardEtaleEvalAway evC P hh)⟩

theorem isUnit_standardEtaleAwayPointedDatum_lift_g (hh : h.map evC = P.f) (hg : gt.map evC = P.g) :
    IsUnit ((standardEtaleAwayPointedDatum δ₂ cT₂ evC P κ hh).π (algebraMap _ (AwayDerivative h) gt)) := by
  show IsUnit (κ (standardEtaleEvalAway evC P hh (algebraMap _ (AwayDerivative h) gt)))
  rw [standardEtaleEvalAway_algebraMap]; exact (isUnit_standardEtaleEvalPolynomial_of_map_eq_g evC P hg).map κ

def standardEtaleAwayLocalizedPointedDatum (hh : h.map evC = P.f) (hg : gt.map evC = P.g) : PointedDatum.{u, v} T :=
  pDatumLocalization (standardEtaleAwayPointedDatum δ₂ cT₂ evC P κ hh) (algebraMap _ (AwayDerivative h) gt) (isUnit_standardEtaleAwayPointedDatum_lift_g δ₂ cT₂ evC P κ hh hg)

end std

section stdmoves

variable {A₂ : Type v} [CommRing A₂] {ρ n : ℕ} {δ₂ : Fin ρ → IntDerivation A₂} {cT₂ : Fin ρ → Fin ρ → Fin ρ → A₂}
  {Cr : Type v} [CommRing Cr] (evC : MvPolynomial (Fin n) A₂ →+* Cr)
  {S : Type v} [CommRing S] [Algebra Cr S] [Algebra A₂ S]
  (P : StandardEtalePresentation Cr S) {T : Type u} [CommRing T] (κ : S →+* T)
  (hN : IsNoetherianRing A₂) (hrat : ∀ k : ℕ, k ≠ 0 → IsUnit (k : A₂))
  (hbrk : ∀ a a' x, δ₂ a (δ₂ a' x) - δ₂ a' (δ₂ a x) = ∑ c, cT₂ a a' c * δ₂ c x)
  {h gt : Polynomial (MvPolynomial (Fin n) A₂)}

include hN hrat hbrk in
theorem mvPolynomialKerPointedDatum_ok : (mvPolynomialKerPointedDatum δ₂ cT₂ evC κ).IsDatumWithIdealInKer := by
  refine ⟨mvPolynomialPresentationDatum_isLieDatum hN hrat hbrk _, fun x hx => ?_⟩
  have hx' : evC x = 0 := hx
  show κ (algebraMap Cr S (evC x)) = 0
  rw [hx', map_zero, map_zero]

include hN hrat hbrk in
theorem standardEtaleDatum_isLieDatum_baseChange_isLieDatum_isRestriction (h : Polynomial (MvPolynomial (Fin n) A₂)) :
    (standardEtaleDatum (mvPolynomialPresentationDatum δ₂ cT₂ (RingHom.ker evC)) h (standardEtaleAwayAction δ₂ cT₂ (RingHom.ker evC) h)).IsLieDatum ∧
    ((mvPolynomialPresentationDatum δ₂ cT₂ (RingHom.ker evC)).baseChange (algebraMap _ (StandardEtaleQuotient h)) (standardEtaleQuotientAction δ₂ cT₂ (RingHom.ker evC) h)).IsLieDatum ∧
    IsRestrictionDatum (standardEtaleDatum (mvPolynomialPresentationDatum δ₂ cT₂ (RingHom.ker evC)) h (standardEtaleAwayAction δ₂ cT₂ (RingHom.ker evC) h)) (algebraMap _ (AwayDerivative h) h)
      (standardEtaleTransversalField _ h) ((mvPolynomialPresentationDatum δ₂ cT₂ (RingHom.ker evC)).baseChange (algebraMap _ (StandardEtaleQuotient h)) (standardEtaleQuotientAction δ₂ cT₂ (RingHom.ker evC) h))
      (Ideal.Quotient.mk _) (standardEtaleRestrict _ h) :=
  standardEtaleDatum_isLieDatum_and_isRestriction.{v} (mvPolynomialPresentationDatum δ₂ cT₂ (RingHom.ker evC)) h (standardEtaleAwayAction δ₂ cT₂ (RingHom.ker evC) h) (standardEtaleQuotientAction δ₂ cT₂ (RingHom.ker evC) h)
    (mvPolynomialPresentationDatum_isLieDatum hN hrat hbrk _) (standardEtaleAwayAction_last δ₂ cT₂ _ h) (standardEtaleAwayAction_castSucc δ₂ cT₂ _ h) (mvPolynomialPresentationDatum_compatible_standardEtaleQuotientAction δ₂ cT₂ _ h)

include hN hrat hbrk in
theorem standardEtaleQuotientPointedDatum_ok (hh : h.map evC = P.f) : (standardEtaleQuotientPointedDatum δ₂ cT₂ evC P κ hh).IsDatumWithIdealInKer := by
  refine ⟨(standardEtaleDatum_isLieDatum_baseChange_isLieDatum_isRestriction evC hN hrat hbrk h).2.1, ?_⟩
  show (RingHom.ker evC).map (algebraMap _ (StandardEtaleQuotient h)) ≤ RingHom.ker (κ.comp (standardEtaleEvalQuotient evC P hh))
  rw [Ideal.map_le_iff_le_comap]
  intro r hr
  have hr' : evC r = 0 := hr
  show κ (standardEtaleEvalQuotient evC P hh (algebraMap _ (StandardEtaleQuotient h) r)) = 0
  rw [algebraMap_etaleQuotient_eq h r]
  show κ (standardEtaleEvalQuotient evC P hh (Ideal.Quotient.mk _ _)) = 0
  rw [standardEtaleEvalQuotient_mk, standardEtaleEvalAway_algebraMap]
  simp [hr']

include hN hrat hbrk in
theorem standardEtaleAwayPointedDatum_ok (hh : h.map evC = P.f) : (standardEtaleAwayPointedDatum δ₂ cT₂ evC P κ hh).IsDatumWithIdealInKer := by
  refine ⟨(standardEtaleDatum_isLieDatum_baseChange_isLieDatum_isRestriction evC hN hrat hbrk h).1, ?_⟩
  show (RingHom.ker evC).map (algebraMap _ (AwayDerivative h)) ⊔ Ideal.span {algebraMap _ (AwayDerivative h) h} ≤
    RingHom.ker (κ.comp (standardEtaleEvalAway evC P hh))
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    have hr' : evC r = 0 := hr
    show κ (standardEtaleEvalAway evC P hh (algebraMap _ (AwayDerivative h) r)) = 0
    rw [algebraMap_awayDerivative_eq h r, standardEtaleEvalAway_algebraMap]
    simp [hr']
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply,
      standardEtaleEvalAway_algebraMap, standardEtaleEvalPolynomial_eq_zero_of_map_eq_f evC P hh, map_zero]

theorem isBaseChangeMove_mvPolynomialKer_standardEtaleQuotient (hh : h.map evC = P.f) : IsBaseChangeMove (mvPolynomialKerPointedDatum δ₂ cT₂ evC κ) (standardEtaleQuotientPointedDatum δ₂ cT₂ evC P κ hh) := by
  have hπ : (κ.comp (standardEtaleEvalQuotient evC P hh)).comp (algebraMap _ (StandardEtaleQuotient h)) = κ.comp (standardEtaleEvalBase evC) := by
    refine RingHom.ext (fun f => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, algebraMap_etaleQuotient_eq h f]
    show κ (standardEtaleEvalQuotient evC P hh (Ideal.Quotient.mk _ _)) = _
    rw [standardEtaleEvalQuotient_mk, standardEtaleEvalAway_algebraMap]
    simp
  exact isBaseChangeMove_of_compatible_hom (D := mvPolynomialKerPointedDatum δ₂ cT₂ evC κ) (D' := standardEtaleQuotientPointedDatum δ₂ cT₂ evC P κ hh)
    (algebraMap (MvPolynomial (Fin n) A₂) (StandardEtaleQuotient h)) rfl
    (fun i f => mvPolynomialPresentationDatum_compatible_standardEtaleQuotientAction δ₂ cT₂ _ h i f) rfl hπ rfl

include hN hrat hbrk in
theorem isRestrictionMove_standardEtaleAway_standardEtaleQuotient (hh : h.map evC = P.f) : IsRestrictionMove (standardEtaleAwayPointedDatum δ₂ cT₂ evC P κ hh) (standardEtaleQuotientPointedDatum δ₂ cT₂ evC P κ hh) := by
  have hπ : (κ.comp (standardEtaleEvalQuotient evC P hh)).comp (etaleQuotientMap h) = κ.comp (standardEtaleEvalAway evC P hh) := by
    refine RingHom.ext (fun f => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, standardEtaleEvalQuotient_mk]
    rfl
  exact ⟨algebraMap _ (AwayDerivative h) h, standardEtaleTransversalField _ h, etaleQuotientMap h, standardEtaleRestrict _ h,
    (standardEtaleDatum_isLieDatum_baseChange_isLieDatum_isRestriction evC hN hrat hbrk h).2.2, hπ, rfl⟩

end stdmoves

end Foliation.AllRanks.Global.Stages

end
