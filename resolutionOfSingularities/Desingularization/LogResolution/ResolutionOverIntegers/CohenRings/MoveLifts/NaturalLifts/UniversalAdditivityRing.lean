import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.UniversalShiftRing
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ReductionToTorsorRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LocalTranslations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

namespace UniversalQuotientRing

open MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing

universe w

variable {p : ℕ} [Fact p.Prime] {n nB r' : ℕ} {S : Type w} [CommRing S]

variable (Ch : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τL : LocalTranslation p Ch r' nB)

theorem span_p_le_span_p_prod_coord_pow : Ideal.span {(p : S)} ≤ Ideal.span {(p : S), ∏ i, Ch.coord i ^ Ch.α i} :=
  Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))

noncomputable def modPToModMonomial : modP p S →+* QuotientPMonomial p Ch := Ideal.Quotient.factor (span_p_le_span_p_prod_coord_pow Ch)

noncomputable def modMonomialToTorsorRing : QuotientPMonomial p Ch →+* TorsorCoordRing p Ch r' :=
  (algebraMap (MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p Ch)) (TorsorCoordRing p Ch r')).comp MvPolynomial.C

noncomputable def torsorVar (k : Fin n ⊕ Fin r') : TorsorCoordRing p Ch r' :=
  algebraMap (MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p Ch)) (TorsorCoordRing p Ch r') (X k : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p Ch))

noncomputable def torsorRingToUniversal : TorsorCoordRing p Ch r' →+* universalRing τL.h τL.tau := (projToUniversal τL.h τL.tau).comp ((toAway τL.h).comp MvPolynomial.C)

noncomputable def polyToUniversal : modPPolyRing p n r' nB S →+* universalRing τL.h τL.tau :=
  eval₂Hom (((torsorRingToUniversal Ch τL).comp (modMonomialToTorsorRing Ch)).comp (modPToModMonomial Ch))
    (Sum.elim (fun k => torsorRingToUniversal Ch τL (torsorVar Ch k))
      (Sum.elim (fun b => projToUniversal τL.h τL.tau (toAway τL.h (X b))) (fun b => toUniversal τL.h τL.tau (X b))))

noncomputable def unitPreimageSubmonoid : Submonoid (modPPolyRing p n r' nB S) := (IsUnit.submonoid (universalRing τL.h τL.tau)).comap (polyToUniversal Ch τL)

abbrev localizedRing : Type w := Localization (unitPreimageSubmonoid Ch τL)

noncomputable def coordinate (i : Fin n) : localizedRing Ch τL :=
  algebraMap (modPPolyRing p n r' nB S) (localizedRing Ch τL) (MvPolynomial.C (Ideal.Quotient.mk _ (Ch.coord i)))

noncomputable def boundaryMonomial : localizedRing Ch τL := ∏ i : Ch.xs, coordinate Ch τL i.1 ^ Ch.α i.1

abbrev quotientByMonomial : Type w := localizedRing Ch τL ⧸ Ideal.span {boundaryMonomial Ch τL}

theorem prod_logCoords_pow_exponent {M : Type*} [CommMonoid M] (y : Fin n → M) :
    ∏ i : Ch.xs, y i.1 ^ Ch.α i.1 = ∏ i, y i ^ Ch.α i := by
  rw [Finset.prod_coe_sort Ch.xs (fun i => y i ^ Ch.α i)]
  exact Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => by rw [Ch.α_zero i hi, pow_zero])

theorem polyToUniversal_C (s : S) : polyToUniversal Ch τL (MvPolynomial.C (Ideal.Quotient.mk _ s)) =
    torsorRingToUniversal Ch τL (modMonomialToTorsorRing Ch (Ideal.Quotient.mk _ s)) := by
  simp [polyToUniversal, modPToModMonomial]

theorem mk_prod_coord_pow_exponent_eq_zero : (Ideal.Quotient.mk _ (∏ i, Ch.coord i ^ Ch.α i) : QuotientPMonomial p Ch) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

theorem algebraMap_C_prod_coord_pow_eq_boundaryMonomial : algebraMap (modPPolyRing p n r' nB S) (localizedRing Ch τL)
    (MvPolynomial.C (Ideal.Quotient.mk _ (∏ i, Ch.coord i ^ Ch.α i))) = boundaryMonomial Ch τL := by
  rw [boundaryMonomial, prod_logCoords_pow_exponent]; simp [coordinate, map_prod, map_pow]

theorem isUnit_polyToUniversal_unitPreimageSubmonoid (m : unitPreimageSubmonoid Ch τL) : IsUnit (polyToUniversal Ch τL m) :=
  (IsUnit.mem_submonoid_iff _).1 (Submonoid.mem_comap.1 m.2)

noncomputable def localizedToUniversal : localizedRing Ch τL →+* universalRing τL.h τL.tau := IsLocalization.lift (M := unitPreimageSubmonoid Ch τL) (isUnit_polyToUniversal_unitPreimageSubmonoid Ch τL)

theorem localizedToUniversal_algebraMap (q : modPPolyRing p n r' nB S) : localizedToUniversal Ch τL (algebraMap _ _ q) = polyToUniversal Ch τL q :=
  IsLocalization.lift_eq _ _

theorem localizedToUniversal_boundaryMonomial : localizedToUniversal Ch τL (boundaryMonomial Ch τL) = 0 := by
  rw [← algebraMap_C_prod_coord_pow_eq_boundaryMonomial, localizedToUniversal_algebraMap, polyToUniversal_C, mk_prod_coord_pow_exponent_eq_zero, map_zero, map_zero]

noncomputable def quotientToUniversal : quotientByMonomial Ch τL →+* universalRing τL.h τL.tau :=
  Ideal.Quotient.lift _ (localizedToUniversal Ch τL) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, localizedToUniversal_boundaryMonomial, mul_zero])

noncomputable def polyToQuotient : modPPolyRing p n r' nB S →+* quotientByMonomial Ch τL := (Ideal.Quotient.mk _).comp (algebraMap _ _)

theorem quotientToUniversal_polyToQuotient (q : modPPolyRing p n r' nB S) : quotientToUniversal Ch τL (polyToQuotient Ch τL q) = polyToUniversal Ch τL q := by
  simp only [quotientToUniversal, polyToQuotient, RingHom.comp_apply, Ideal.Quotient.lift_mk, localizedToUniversal_algebraMap]

theorem quotientToUniversal_mk (c : localizedRing Ch τL) : quotientToUniversal Ch τL (Ideal.Quotient.mk _ c) = localizedToUniversal Ch τL c :=
  Ideal.Quotient.lift_mk _ _ _

theorem isUnit_of_isUnit_quotientToUniversal (y : quotientByMonomial Ch τL) (hy : IsUnit (quotientToUniversal Ch τL y)) : IsUnit y := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective (unitPreimageSubmonoid Ch τL) c
  rw [quotientToUniversal_mk] at hy
  have h1 := IsLocalization.mk'_spec (localizedRing Ch τL) a m
  have hm : IsUnit (algebraMap _ (localizedRing Ch τL) (m : modPPolyRing p n r' nB S)) := IsLocalization.map_units _ m
  have ha : IsUnit (polyToUniversal Ch τL a) := by
    have e : localizedToUniversal Ch τL (algebraMap _ _ a) =
        localizedToUniversal Ch τL (IsLocalization.mk' (localizedRing Ch τL) a m) *
          localizedToUniversal Ch τL (algebraMap _ _ (m : modPPolyRing p n r' nB S)) := by
      rw [← map_mul, h1]
    rw [localizedToUniversal_algebraMap] at e
    rw [e]; exact hy.mul (hm.map _)
  have hau : IsUnit (algebraMap _ (localizedRing Ch τL) a) :=
    IsLocalization.map_units (localizedRing Ch τL)
      (⟨a, Submonoid.mem_comap.2 ((IsUnit.mem_submonoid_iff _).2 ha)⟩ : unitPreimageSubmonoid Ch τL)
  rw [← h1] at hau
  exact (isUnit_of_mul_isUnit_left hau).map _

end UniversalQuotientRing

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
