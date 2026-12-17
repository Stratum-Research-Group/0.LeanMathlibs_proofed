import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.UniversalAdditivityRing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

namespace UniversalQuotientRing
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing

open MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe w

variable {p : ℕ} [Fact p.Prime] {n nB r' : ℕ} {S : Type w} [CommRing S]
variable (Ch : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τL : LocalTranslation p Ch r' nB)

noncomputable def modMonomialToQuotient : QuotientPMonomial p Ch →+* quotientByMonomial Ch τL :=
  Ideal.Quotient.lift _ ((polyToQuotient Ch τL).comp ((MvPolynomial.C).comp (Ideal.Quotient.mk (Ideal.span {(p : S)}))))
    (fun a ha => by
      have hle : Ideal.span {(p : S), ∏ i, Ch.coord i ^ Ch.α i} ≤
          RingHom.ker ((polyToQuotient Ch τL).comp ((MvPolynomial.C).comp (Ideal.Quotient.mk (Ideal.span {(p : S)})))) := by
        rw [Ideal.span_le]
        rintro x (rfl | rfl)
        · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, RingHom.comp_apply,
            Ideal.Quotient.mk_singleton_self, map_zero, map_zero]
        · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, RingHom.comp_apply, polyToQuotient, RingHom.comp_apply,
            algebraMap_C_prod_coord_pow_eq_boundaryMonomial]
          exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
      exact hle ha)

theorem modMonomialToQuotient_mk (s : S) : modMonomialToQuotient Ch τL (Ideal.Quotient.mk _ s) =
    polyToQuotient Ch τL (MvPolynomial.C (Ideal.Quotient.mk _ s)) := Ideal.Quotient.lift_mk _ _ _

noncomputable def torsorPolyToQuotient : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p Ch) →+* quotientByMonomial Ch τL :=
  eval₂Hom (modMonomialToQuotient Ch τL) (fun k => polyToQuotient Ch τL (X (Sum.inl k)))

theorem quotientToUniversal_comp_torsorPolyToQuotient : (quotientToUniversal Ch τL).comp (torsorPolyToQuotient Ch τL) =
    (torsorRingToUniversal Ch τL).comp (algebraMap (MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p Ch)) (TorsorCoordRing p Ch r')) := by
  apply MvPolynomial.ringHom_ext
  · intro s1
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s1
    simp only [RingHom.comp_apply, torsorPolyToQuotient, eval₂Hom_C, modMonomialToQuotient_mk, quotientToUniversal_polyToQuotient, polyToUniversal_C]
    rfl
  · intro k
    simp only [RingHom.comp_apply, torsorPolyToQuotient, eval₂Hom_X', quotientToUniversal_polyToQuotient, polyToUniversal, eval₂Hom_X', Sum.elim_inl]
    rfl

theorem isUnit_torsorPolyToQuotient_prod_X : IsUnit (torsorPolyToQuotient Ch τL ((∏ i ∈ Ch.xs, MvPolynomial.X (Sum.inl i)) * ∏ e : Fin r', MvPolynomial.X (Sum.inr e))) := by
  apply isUnit_of_isUnit_quotientToUniversal
  rw [← RingHom.comp_apply, quotientToUniversal_comp_torsorPolyToQuotient, RingHom.comp_apply]
  exact (IsLocalization.Away.algebraMap_isUnit _).map _

noncomputable def torsorRingToQuotient : TorsorCoordRing p Ch r' →+* quotientByMonomial Ch τL := IsLocalization.Away.lift _ (isUnit_torsorPolyToQuotient_prod_X Ch τL)

theorem torsorRingToQuotient_algebraMap (q : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p Ch)) :
    torsorRingToQuotient Ch τL (algebraMap _ (TorsorCoordRing p Ch r') q) = torsorPolyToQuotient Ch τL q := IsLocalization.Away.lift_eq _ _ q

theorem quotientToUniversal_comp_torsorRingToQuotient : (quotientToUniversal Ch τL).comp (torsorRingToQuotient Ch τL) = torsorRingToUniversal Ch τL := by
  apply IsLocalization.ringHom_ext
    (Submonoid.powers ((∏ i ∈ Ch.xs, MvPolynomial.X (Sum.inl i)) * ∏ e : Fin r', MvPolynomial.X (Sum.inr e) :
      MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p Ch)))
  refine RingHom.ext fun q => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, torsorRingToQuotient_algebraMap, ← RingHom.comp_apply, quotientToUniversal_comp_torsorPolyToQuotient, RingHom.comp_apply]

noncomputable def torsorBasePolyToQuotient : MvPolynomial (Fin nB) (TorsorCoordRing p Ch r') →+* quotientByMonomial Ch τL :=
  eval₂Hom (torsorRingToQuotient Ch τL) (fun b => polyToQuotient Ch τL (X (Sum.inr (Sum.inl b))))

theorem quotientToUniversal_comp_torsorBasePolyToQuotient : (quotientToUniversal Ch τL).comp (torsorBasePolyToQuotient Ch τL) = (projToUniversal τL.h τL.tau).comp (toAway τL.h) := by
  apply MvPolynomial.ringHom_ext
  · intro e
    simp only [RingHom.comp_apply, torsorBasePolyToQuotient, eval₂Hom_C]
    rw [← RingHom.comp_apply (quotientToUniversal Ch τL), quotientToUniversal_comp_torsorRingToQuotient]; rfl
  · intro b
    simp only [RingHom.comp_apply, torsorBasePolyToQuotient, eval₂Hom_X', quotientToUniversal_polyToQuotient, polyToUniversal, Sum.elim_inr, Sum.elim_inl]

theorem isUnit_torsorBasePolyToQuotient_denom : IsUnit (torsorBasePolyToQuotient Ch τL τL.h) := by
  apply isUnit_of_isUnit_quotientToUniversal
  rw [← RingHom.comp_apply, quotientToUniversal_comp_torsorBasePolyToQuotient, RingHom.comp_apply]
  exact (IsLocalization.Away.algebraMap_isUnit _).map _

noncomputable def awayToQuotient : Localization.Away τL.h →+* quotientByMonomial Ch τL := IsLocalization.Away.lift τL.h (isUnit_torsorBasePolyToQuotient_denom Ch τL)

theorem awayToQuotient_toAway (q : MvPolynomial (Fin nB) (TorsorCoordRing p Ch r')) : awayToQuotient Ch τL (toAway τL.h q) = torsorBasePolyToQuotient Ch τL q :=
  IsLocalization.Away.lift_eq _ _ q

theorem quotientToUniversal_comp_awayToQuotient : (quotientToUniversal Ch τL).comp (awayToQuotient Ch τL) = projToUniversal τL.h τL.tau := by
  apply IsLocalization.ringHom_ext (Submonoid.powers τL.h)
  refine RingHom.ext fun q => ?_
  show quotientToUniversal Ch τL (awayToQuotient Ch τL (toAway τL.h q)) = projToUniversal τL.h τL.tau (toAway τL.h q)
  rw [awayToQuotient_toAway, ← RingHom.comp_apply (quotientToUniversal Ch τL), quotientToUniversal_comp_torsorBasePolyToQuotient, RingHom.comp_apply]

noncomputable def extraVarRingToQuotient : Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.extraVarRing τL.h →+* quotientByMonomial Ch τL :=
  eval₂Hom (awayToQuotient Ch τL) (fun b => polyToQuotient Ch τL (X (Sum.inr (Sum.inr b))))

theorem quotientToUniversal_comp_extraVarRingToQuotient : (quotientToUniversal Ch τL).comp (extraVarRingToQuotient Ch τL) = toUniversal τL.h τL.tau := by
  apply MvPolynomial.ringHom_ext
  · intro z
    simp only [RingHom.comp_apply, extraVarRingToQuotient, eval₂Hom_C]
    rw [← RingHom.comp_apply (quotientToUniversal Ch τL), quotientToUniversal_comp_awayToQuotient]; rfl
  · intro b
    simp only [RingHom.comp_apply, extraVarRingToQuotient, eval₂Hom_X', quotientToUniversal_polyToQuotient, polyToUniversal, Sum.elim_inr]

theorem isUnit_extraVarRingToQuotient_shiftMulTauEval : IsUnit (extraVarRingToQuotient Ch τL (shiftMulTauEval τL.h τL.tau)) := by
  apply isUnit_of_isUnit_quotientToUniversal
  rw [← RingHom.comp_apply, quotientToUniversal_comp_extraVarRingToQuotient]
  exact IsLocalization.Away.algebraMap_isUnit _

noncomputable def universalToQuotient : universalRing τL.h τL.tau →+* quotientByMonomial Ch τL := IsLocalization.Away.lift _ (isUnit_extraVarRingToQuotient_shiftMulTauEval Ch τL)

theorem universalToQuotient_toUniversal (q : Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.extraVarRing τL.h) : universalToQuotient Ch τL (toUniversal τL.h τL.tau q) = extraVarRingToQuotient Ch τL q :=
  IsLocalization.Away.lift_eq _ _ q

theorem quotientToUniversal_comp_universalToQuotient : (quotientToUniversal Ch τL).comp (universalToQuotient Ch τL) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (shiftMulTauEval τL.h τL.tau))
  refine RingHom.ext fun q => ?_
  show quotientToUniversal Ch τL (universalToQuotient Ch τL (toUniversal τL.h τL.tau q)) = toUniversal τL.h τL.tau q
  rw [universalToQuotient_toUniversal, ← RingHom.comp_apply (quotientToUniversal Ch τL), quotientToUniversal_comp_extraVarRingToQuotient]

theorem universalToQuotient_injective : Function.Injective (universalToQuotient Ch τL) :=
  Function.LeftInverse.injective (g := quotientToUniversal Ch τL) (fun x => RingHom.congr_fun (quotientToUniversal_comp_universalToQuotient Ch τL) x)

theorem universalToQuotient_projToUniversal (z : Localization.Away τL.h) : universalToQuotient Ch τL (projToUniversal τL.h τL.tau z) = awayToQuotient Ch τL z := by
  show universalToQuotient Ch τL (toUniversal τL.h τL.tau (MvPolynomial.C z)) = _
  rw [universalToQuotient_toUniversal]; simp [extraVarRingToQuotient]

theorem universalToQuotient_toUniversal_X (b : Fin nB) : universalToQuotient Ch τL (toUniversal τL.h τL.tau (X b)) = polyToQuotient Ch τL (X (Sum.inr (Sum.inr b))) := by
  rw [universalToQuotient_toUniversal]; simp [extraVarRingToQuotient]

theorem universalToQuotient_projToUniversal_toAway_X (b : Fin nB) : universalToQuotient Ch τL (projToUniversal τL.h τL.tau (toAway τL.h (X b))) = polyToQuotient Ch τL (X (Sum.inr (Sum.inl b))) := by
  rw [universalToQuotient_projToUniversal, awayToQuotient_toAway]; simp [torsorBasePolyToQuotient]

theorem universalToQuotient_projToUniversal_toAway_C (e : TorsorCoordRing p Ch r') : universalToQuotient Ch τL (projToUniversal τL.h τL.tau (toAway τL.h (MvPolynomial.C e))) = torsorRingToQuotient Ch τL e := by
  rw [universalToQuotient_projToUniversal, awayToQuotient_toAway]; simp [torsorBasePolyToQuotient]

theorem torsorRingToQuotient_ofChartRing (s : S) : torsorRingToQuotient Ch τL (ofChartRing (p := p) (r' := r') Ch s) = polyToQuotient Ch τL (MvPolynomial.C (Ideal.Quotient.mk _ s)) := by
  rw [ofChartRing, torsorRingToQuotient_algebraMap]; simp [torsorPolyToQuotient, modMonomialToQuotient_mk]

theorem torsorRingToQuotient_torsorVar (k : Fin n ⊕ Fin r') : torsorRingToQuotient Ch τL (torsorVar Ch k) = polyToQuotient Ch τL (X (Sum.inl k)) := by
  rw [torsorVar, torsorRingToQuotient_algebraMap]; simp [torsorPolyToQuotient]

end UniversalQuotientRing

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
