import Desingularization.MathlibCompat.RingHom
import Foliation.AllRanks.Resolution.EtaleRestrictionDatum

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

set_option backward.isDefEq.respectTransparency false

theorem act_single {N : Type*} [CommRing N] (Δ : DerivationDatum N) (i : Fin Δ.rank) (v f : N) :
    Δ.action (Pi.single i v) f = v * Δ.derivation i f := by
  simp [DerivationDatum.action, Pi.single_apply]

section betaR

variable {M : Type u} [CommRing M] {Δ : DerivationDatum M} {h : M[X]} {Db : Fin (Δ.rank + 1) → IntDerivation (AwayDerivative h)}
  {Dq : Fin Δ.rank → IntDerivation (StandardEtaleQuotient h)}

theorem etaleQuotientMap_awayDerivativeMap_self : etaleQuotientMap h (awayDerivativeMap h h) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

theorem standardEtaleDatum_act (η : Fin (standardEtaleDatum Δ h Db).rank → AwayDerivative h) (f : AwayDerivative h) :
    (standardEtaleDatum Δ h Db).action η f =
      (∑ i : Fin Δ.rank, η i.castSucc * Db i.castSucc f) + η (Fin.last Δ.rank) * Db (Fin.last Δ.rank) f := by
  show ∑ k, η k * Db k f = _
  exact Fin.sum_univ_castSucc (fun k => η k * Db k f)

theorem standardEtaleDatum_mem_G_iff (hl : ∀ p : M[X], Db (Fin.last Δ.rank) (awayDerivativeMap h p) = awayDerivativeMap h (derivative p))
    (η : Fin (standardEtaleDatum Δ h Db).rank → AwayDerivative h) :
    η ∈ (standardEtaleDatum Δ h Db).fieldsVanishingOn [awayDerivativeMap h h] ↔
      (∑ i : Fin Δ.rank, η i.castSucc * Db i.castSucc (awayDerivativeMap h h)) +
        η (Fin.last Δ.rank) * awayDerivativeMap h (derivative h) = 0 := by
  simp only [DerivationDatum.fieldsVanishingOn, Set.mem_ofPred_eq, List.mem_singleton, forall_eq, standardEtaleDatum_act, hl]

theorem standardEtaleDatum_last_eq_of_mem_G (hl : ∀ p : M[X], Db (Fin.last Δ.rank) (awayDerivativeMap h p) = awayDerivativeMap h (derivative p))
    (η : Fin (standardEtaleDatum Δ h Db).rank → AwayDerivative h) (hη : η ∈ (standardEtaleDatum Δ h Db).fieldsVanishingOn [awayDerivativeMap h h]) :
    η (Fin.last Δ.rank) = -(∑ i : Fin Δ.rank, η i.castSucc * Db i.castSucc (awayDerivativeMap h h)) * invDerivative h := by
  have e := (standardEtaleDatum_mem_G_iff hl η).mp hη
  linear_combination (invDerivative h) * e - η (Fin.last Δ.rank) * invDerivative_mul h

def quotientDerivationDefect (Δ : DerivationDatum M) (h : M[X]) (Db : Fin (Δ.rank + 1) → IntDerivation (AwayDerivative h))
    (Dq : Fin Δ.rank → IntDerivation (StandardEtaleQuotient h)) (i : Fin Δ.rank) (f : AwayDerivative h) : StandardEtaleQuotient h :=
  Dq i (etaleQuotientMap h f) - (etaleQuotientMap h (Db i.castSucc f) -
    etaleQuotientMap h (Db i.castSucc (awayDerivativeMap h h) * invDerivative h) * etaleQuotientMap h (Db (Fin.last Δ.rank) f))

theorem isDerivationAlong_quotientDerivationDefect (i : Fin Δ.rank) : IsDerivationAlong (etaleQuotientMap h) (quotientDerivationDefect Δ h Db Dq i) :=
  (isDerivationAlong_derivation_comp (Dq i) (etaleQuotientMap h)).sub
    ((isDerivationAlong_comp_derivation (Db i.castSucc) (etaleQuotientMap h)).sub
      ((isDerivationAlong_comp_derivation (Db (Fin.last Δ.rank)) (etaleQuotientMap h)).const_mul _))

theorem etaleQuotient_derivation_formula (hl : ∀ p : M[X], Db (Fin.last Δ.rank) (awayDerivativeMap h p) = awayDerivativeMap h (derivative p))
    (hc : ∀ (i : Fin Δ.rank) (p : M[X]), Db i.castSucc (awayDerivativeMap h p) = awayDerivativeMap h (derivationCoeffwise (Δ.derivation i) p))
    (hq : Δ.CompatibleDerivations (algebraMap M (StandardEtaleQuotient h)) Dq) (i : Fin Δ.rank) (f : AwayDerivative h) :
    Dq i (etaleQuotientMap h f) = etaleQuotientMap h (Db i.castSucc f) -
      etaleQuotientMap h (Db i.castSucc (awayDerivativeMap h h) * invDerivative h) * etaleQuotientMap h (Db (Fin.last Δ.rank) f) := by
  have hF := isDerivationAlong_quotientDerivationDefect (Δ := Δ) (Db := Db) (Dq := Dq) i
  have hq' : ∀ k a, Dq k (algebraMap M (StandardEtaleQuotient h) a) = algebraMap M (StandardEtaleQuotient h) (Δ.derivation k a) := hq
  have h0 : ∀ a : M, quotientDerivationDefect Δ h Db Dq i (awayDerivativeMap h (C a)) = 0 := by
    intro a
    unfold quotientDerivationDefect
    rw [hc, hl, derivationCoeffwise_constant, derivative_C, _root_.map_zero, _root_.map_zero, mul_zero, sub_zero]
    simp only [← algebraMap_etaleQuotient_eq, hq', sub_self]
  have hvx : etaleQuotientMap h (Db i.castSucc (awayDerivativeMap h h) * invDerivative h) * etaleQuotientMap h (awayDerivativeMap h (derivative h)) =
      etaleQuotientMap h (Db i.castSucc (awayDerivativeMap h h)) := by
    rw [← _root_.map_mul (etaleQuotientMap h), mul_assoc, invDerivative_mul, mul_one]
  have hFx : quotientDerivationDefect Δ h Db Dq i (awayDerivativeMap h h) = 0 := by
    unfold quotientDerivationDefect
    rw [etaleQuotientMap_awayDerivativeMap_self, _root_.map_zero, hl h, hvx, sub_self, sub_zero]
  have hX : quotientDerivationDefect Δ h Db Dq i (awayDerivativeMap h X) = 0 := by
    have e := hF.apply_algebraMap_polynomial h0 h
    rw [hFx] at e
    have hu : IsUnit (etaleQuotientMap h (awayDerivativeMap h (derivative h))) :=
      (IsLocalization.Away.algebraMap_isUnit (derivative h)).map _
    exact (hu.mul_right_eq_zero).mp e.symm
  have hA : ∀ p : M[X], quotientDerivationDefect Δ h Db Dq i (algebraMap M[X] (AwayDerivative h) p) = 0 := fun p => by
    rw [hF.apply_algebraMap_polynomial h0 p, hX, mul_zero]
  have := hF.eq_zero_of_isLocalization (Submonoid.powers (derivative h)) hA f
  unfold quotientDerivationDefect at this
  exact sub_eq_zero.mp this

theorem act_standardEtaleRestrict_etaleQuotientMap (hl : ∀ p : M[X], Db (Fin.last Δ.rank) (awayDerivativeMap h p) = awayDerivativeMap h (derivative p))
    (hc : ∀ (i : Fin Δ.rank) (p : M[X]), Db i.castSucc (awayDerivativeMap h p) = awayDerivativeMap h (derivationCoeffwise (Δ.derivation i) p))
    (hq : Δ.CompatibleDerivations (algebraMap M (StandardEtaleQuotient h)) Dq)
    (η : Fin (standardEtaleDatum Δ h Db).rank → AwayDerivative h) (hη : η ∈ (standardEtaleDatum Δ h Db).fieldsVanishingOn [awayDerivativeMap h h])
    (f : AwayDerivative h) :
    (Δ.baseChange (algebraMap M (StandardEtaleQuotient h)) Dq).action (standardEtaleRestrict Δ h η) (etaleQuotientMap h f) =
      etaleQuotientMap h ((standardEtaleDatum Δ h Db).action η f) := by
  have hlast := standardEtaleDatum_last_eq_of_mem_G hl η hη
  show ∑ i : Fin Δ.rank, etaleQuotientMap h (η i.castSucc) * Dq i (etaleQuotientMap h f) = _
  rw [standardEtaleDatum_act, hlast]
  simp only [etaleQuotient_derivation_formula hl hc hq, RingHom.map_add, _root_.map_mul, RingHom.map_neg, RingHom.map_finsetSum, mul_sub, Finset.sum_sub_distrib,
    neg_mul, Finset.sum_mul, mul_assoc]
  ring

set_option maxHeartbeats 1600000 in
theorem standardEtaleDatum_isRestriction (hl : ∀ p : M[X], Db (Fin.last Δ.rank) (awayDerivativeMap h p) = awayDerivativeMap h (derivative p))
    (hc : ∀ (i : Fin Δ.rank) (p : M[X]), Db i.castSucc (awayDerivativeMap h p) = awayDerivativeMap h (derivationCoeffwise (Δ.derivation i) p))
    (hq : Δ.CompatibleDerivations (algebraMap M (StandardEtaleQuotient h)) Dq) :
    IsRestrictionDatum (standardEtaleDatum Δ h Db) (algebraMap M[X] (AwayDerivative h) h) (standardEtaleTransversalField Δ h)
      (Δ.baseChange (algebraMap M (StandardEtaleQuotient h)) Dq) (Ideal.Quotient.mk _) (standardEtaleRestrict Δ h) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  · show (standardEtaleDatum Δ h Db).action (Pi.single (Fin.last Δ.rank) (invDerivative h)) (awayDerivativeMap h h) = 1
    rw [act_single]
    show invDerivative h * Db (Fin.last Δ.rank) (awayDerivativeMap h h) = 1
    rw [hl h, invDerivative_mul]
  · exact Ideal.Quotient.mk_surjective
  · exact Ideal.mk_ker
  · intro η'
    have hs : ∀ i : Fin Δ.rank, ∃ a : AwayDerivative h, etaleQuotientMap h a = η' i := fun i => Ideal.Quotient.mk_surjective (η' i)
    choose η0 hη0 using hs
    refine ⟨snocOfLast (-(∑ i, η0 i * Db i.castSucc (awayDerivativeMap h h)) * invDerivative h) η0, ?_, ?_⟩
    · refine (standardEtaleDatum_mem_G_iff hl _).mpr ?_
      simp only [snocOfLast_last, snocOfLast_castSucc]
      linear_combination (-(∑ i, η0 i * Db i.castSucc (awayDerivativeMap h h))) * invDerivative_mul h
    · funext i
      show etaleQuotientMap h (snocOfLast _ η0 i.castSucc) = η' i
      rw [snocOfLast_castSucc]
      exact hη0 i
  · intro η _ ζ _ f
    funext i
    show etaleQuotientMap h (f * η i.castSucc + ζ i.castSucc) =
      etaleQuotientMap h f * etaleQuotientMap h (η i.castSucc) + etaleQuotientMap h (ζ i.castSucc)
    rw [RingHom.map_add, _root_.map_mul]
  · intro η hη
    constructor
    · intro h0
      have hd : ∀ i : Fin Δ.rank, ∃ c, η i.castSucc = awayDerivativeMap h h * c := fun i =>
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun h0 i))
      choose ζ' hζ' using hd
      refine ⟨snocOfLast (-(∑ i, ζ' i * Db i.castSucc (awayDerivativeMap h h)) * invDerivative h) ζ', ?_, ?_⟩
      · refine (standardEtaleDatum_mem_G_iff hl _).mpr ?_
        simp only [snocOfLast_last, snocOfLast_castSucc]
        linear_combination (-(∑ i, ζ' i * Db i.castSucc (awayDerivativeMap h h))) * invDerivative_mul h
      · have hlast := standardEtaleDatum_last_eq_of_mem_G hl η hη
        funext k
        induction k using Fin.lastCases with
        | last =>
          show η (Fin.last Δ.rank) = awayDerivativeMap h h * snocOfLast _ ζ' (Fin.last Δ.rank)
          rw [snocOfLast_last, hlast]
          have hs : ∑ i : Fin Δ.rank, η i.castSucc * Db i.castSucc (awayDerivativeMap h h) =
              awayDerivativeMap h h * ∑ i, ζ' i * Db i.castSucc (awayDerivativeMap h h) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => by rw [hζ' i]; ring)
          rw [hs]; ring
        | cast i =>
          show η i.castSucc = awayDerivativeMap h h * snocOfLast _ ζ' i.castSucc
          rw [snocOfLast_castSucc]
          exact hζ' i
    · rintro ⟨ζ, _, rfl⟩
      funext i
      show etaleQuotientMap h (awayDerivativeMap h h * ζ i.castSucc) = 0
      rw [_root_.map_mul, etaleQuotientMap_awayDerivativeMap_self, zero_mul]
  · intro η hη f
    exact act_standardEtaleRestrict_etaleQuotientMap hl hc hq η hη f
  · intro η hη ζ hζ
    funext k
    have e1 := act_standardEtaleRestrict_etaleQuotientMap hl hc hq η hη (ζ k.castSucc)
    have e2 := act_standardEtaleRestrict_etaleQuotientMap hl hc hq ζ hζ (η k.castSucc)
    show etaleQuotientMap h ((∑ i, ∑ j, η i * ζ j * (standardEtaleDatum Δ h Db).structConst i j k.castSucc) +
        (standardEtaleDatum Δ h Db).action η (ζ k.castSucc) - (standardEtaleDatum Δ h Db).action ζ (η k.castSucc)) =
      (∑ i : Fin Δ.rank, ∑ j : Fin Δ.rank, standardEtaleRestrict Δ h η i * standardEtaleRestrict Δ h ζ j *
        algebraMap M (StandardEtaleQuotient h) (Δ.structConst i j k)) +
      (Δ.baseChange (algebraMap M (StandardEtaleQuotient h)) Dq).action (standardEtaleRestrict Δ h η) (standardEtaleRestrict Δ h ζ k) -
      (Δ.baseChange (algebraMap M (StandardEtaleQuotient h)) Dq).action (standardEtaleRestrict Δ h ζ) (standardEtaleRestrict Δ h η k)
    rw [RingHom.map_sub, RingHom.map_add, ← e1, ← e2]
    congr 2
    rw [RingHom.map_finsetSum, standardEtaleDatum_sum_fin_rank]
    simp only [standardEtaleDatum_structureConst, polynomialDatum_structureConst_last, _root_.map_zero, mul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [RingHom.map_finsetSum, standardEtaleDatum_sum_fin_rank]
    simp only [polynomialDatum_structureConst_castSucc_last, polynomialDatum_structureConst_castSucc, _root_.map_zero, mul_zero, add_zero, _root_.map_mul, algebraMap_etaleQuotient_eq]
    rfl
  · show Δ.ideal.map (algebraMap M (StandardEtaleQuotient h)) =
      (Δ.ideal.map (algebraMap M (AwayDerivative h)) ⊔ Ideal.span {awayDerivativeMap h h}).map (etaleQuotientMap h)
    rw [Ideal.map_sup, Ideal.map_map, Ideal.map_span, Set.image_singleton, etaleQuotientMap_awayDerivativeMap_self,
      Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq]
    rfl

end betaR

theorem standardEtaleDatum_isLieDatum_and_isRestriction : AnyUniverse.LocalizedHypersurfaceRestrictsToEtale.{u} := by
  intro M _ Δ h Db Dq hΔ hl hc hq
  exact ⟨standardEtaleDatum_isLieDatum hΔ hl hc, baseChange_etaleQuotient_isLieDatum hΔ hq, standardEtaleDatum_isRestriction hl hc hq⟩

end Foliation.AllRanks.Resolution

end
