import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionSpanMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace CompletedCoordinateChart
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement

theorem exists_isPBasisPair_noetherian_lift (p : ℕ) [Fact p.Prime] (hFL : FlatPAdicLiftExists.{u} p) {Rb : Type u} [CommRing Rb] [CharP Rb p]
    [IsNoetherianRing Rb] {n : ℕ} (tb : Fin n → Rb) (htb : IsPBasisOfRing p tb) :
    ∃ (S0 : Type u) (_ : CommRing S0) (t0 : Fin n → S0) (e0 : S0 ⧸ Ideal.span {(p : S0)} ≃+* Rb),
      IsPBasisPair p t0 ∧ IsNoetherianRing S0 ∧ ∀ i, e0 (Ideal.Quotient.mk _ (t0 i)) = tb i := by
  obtain ⟨S0, inst, hreg, hc, ⟨e0⟩⟩ := hFL Rb n tb htb
  letI := inst
  have hl : ∀ i, ∃ s : S0, e0 (Ideal.Quotient.mk _ s) = tb i := fun i => by
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (e0.symm (tb i))
    exact ⟨s, by rw [hs, RingEquiv.apply_symm_apply]⟩
  choose t0 ht0 using hl
  haveI : IsNoetherianRing (S0 ⧸ Ideal.span {(p : S0)}) := isNoetherianRing_of_ringEquiv Rb e0.symm
  exact ⟨S0, inst, t0, e0, ⟨hreg, hc, isPBasisOfRing_of_ringEquiv e0 _ tb ht0 htb⟩,
    isNoetherianRing_of_isAdicComplete_of_quotient _ hc inferInstance, ht0⟩

noncomputable abbrev pMonomialIdeal (p : ℕ) {S0 : Type u} [CommRing S0] {n : ℕ} (t0 : Fin n → S0) (α : Fin n → ℕ) :
    Ideal (Localization.Away (1 : S0)) :=
  Ideal.span {(p : Localization.Away (1 : S0)), algebraMap S0 _ (monomial t0 α)}

abbrev CompletedCoordRing (p : ℕ) {S0 : Type u} [CommRing S0] {n : ℕ} (t0 : Fin n → S0) (α : Fin n → ℕ) : Type u :=
  AdicCompletion (pMonomialIdeal p t0 α) (Localization.Away (1 : S0))

noncomputable def completedCoord (p : ℕ) {S0 : Type u} [CommRing S0] {n : ℕ} (t0 : Fin n → S0) (α : Fin n → ℕ) (i : Fin n) :
    CompletedCoordRing p t0 α :=
  algebraMap _ (CompletedCoordRing p t0 α) (algebraMap S0 (Localization.Away (1 : S0)) (t0 i))

theorem pMonomialIdeal_fg (p : ℕ) {S0 : Type u} [CommRing S0] {n : ℕ} (t0 : Fin n → S0) (α : Fin n → ℕ) :
    (pMonomialIdeal p t0 α).FG :=
  Submodule.fg_span ((Set.finite_singleton _).insert _)

theorem map_pMonomialIdeal_completedCoordRing (p : ℕ) {S0 : Type u} [CommRing S0] {n : ℕ} (t0 : Fin n → S0) (α : Fin n → ℕ) :
    (pMonomialIdeal p t0 α).map (algebraMap _ (CompletedCoordRing p t0 α)) = Ideal.span {(p : CompletedCoordRing p t0 α), monomial (completedCoord p t0 α) α} := by
  rw [Ideal.map_span, Set.image_pair, map_natCast, map_monomial, map_monomial]
  rfl

theorem isPBasisPair_completedCoord_and_isNoetherianRing (p : ℕ) [Fact p.Prime] {S0 : Type u} [CommRing S0] [IsNoetherianRing S0] {n : ℕ}
    (t0 : Fin n → S0) (α : Fin n → ℕ) (hCN : AdicCompletionNoetherian.{u}) (hF : IsPBasisPair p t0) :
    IsPBasisPair p (completedCoord p t0 α) ∧ IsNoetherianRing (CompletedCoordRing p t0 α) :=
  isPBasisPair_adicCompletion_away (Fact.out) hCN hF 1 (pMonomialIdeal p t0 α) (Ideal.subset_span (Set.mem_insert _ _))

theorem isAdicComplete_completedCoordRing (p : ℕ) {S0 : Type u} [CommRing S0] {n : ℕ} (t0 : Fin n → S0) (α : Fin n → ℕ) :
    IsAdicComplete (Ideal.span {(p : CompletedCoordRing p t0 α), monomial (completedCoord p t0 α) α}) (CompletedCoordRing p t0 α) := by
  rw [← map_pMonomialIdeal_completedCoordRing]
  exact AdicCompletion.isAdicComplete_self _ (pMonomialIdeal_fg p t0 α)

section
variable (p : ℕ) {S0 : Type u} [CommRing S0] {n : ℕ} (α : Fin n → ℕ) {Rb : Type u} [CommRing Rb]
  (tb : Fin n → Rb) (e0 : S0 ⧸ Ideal.span {(p : S0)} ≃+* Rb) {R : Type u} [CommRing R] (tR : Fin n → R)
  (e : Rb ⧸ Ideal.span {monomial tb α} ≃+* R ⧸ Ideal.span {monomial tR α})

noncomputable def toQuotientMonomial : S0 →+* R ⧸ Ideal.span {monomial tR α} :=
  e.toRingHom.comp ((Ideal.Quotient.mk _).comp (e0.toRingHom.comp (Ideal.Quotient.mk _)))

theorem toQuotientMonomial_surjective : Function.Surjective (toQuotientMonomial p α tb e0 tR e) :=
  e.surjective.comp (Ideal.Quotient.mk_surjective.comp (e0.surjective.comp Ideal.Quotient.mk_surjective))

theorem toQuotientMonomial_p_eq_zero : toQuotientMonomial p α tb e0 tR e (p : S0) = 0 := by
  simp only [toQuotientMonomial, RingHom.comp_apply]
  rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
  simp

theorem equiv_mk_monomial_eq_monomial (t0 : Fin n → S0) (ht0 : ∀ i, e0 (Ideal.Quotient.mk _ (t0 i)) = tb i) :
    e0 (Ideal.Quotient.mk _ (monomial t0 α)) = monomial tb α := by
  have := map_monomial (e0.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {(p : S0)}))) t0 α
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, ht0] at this
  exact this

theorem toQuotientMonomial_monomial_eq_zero (t0 : Fin n → S0) (ht0 : ∀ i, e0 (Ideal.Quotient.mk _ (t0 i)) = tb i) :
    toQuotientMonomial p α tb e0 tR e (monomial t0 α) = 0 := by
  simp only [toQuotientMonomial, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [equiv_mk_monomial_eq_monomial p α tb e0 t0 ht0, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]

theorem mem_span_of_toQuotientMonomial_eq_zero (t0 : Fin n → S0) (ht0 : ∀ i, e0 (Ideal.Quotient.mk _ (t0 i)) = tb i) (s : S0)
    (hs : toQuotientMonomial p α tb e0 tR e s = 0) : s ∈ Ideal.span {(p : S0), monomial t0 α} := by
  simp only [toQuotientMonomial, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at hs
  have h1 := (map_eq_zero_iff e e.injective).1 hs
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h1
  obtain ⟨c, hc⟩ := h1
  obtain ⟨s1, hs1⟩ := Ideal.Quotient.mk_surjective (e0.symm c)
  have hs1' : e0 (Ideal.Quotient.mk _ s1) = c := by rw [hs1, RingEquiv.apply_symm_apply]
  have h2 : e0 (Ideal.Quotient.mk _ (s - s1 * monomial t0 α)) = 0 := by
    rw [map_sub, map_mul, map_sub, map_mul, hs1', equiv_mk_monomial_eq_monomial p α tb e0 t0 ht0, hc, sub_self]
  have h3 := (map_eq_zero_iff e0 e0.injective).1 h2
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h3
  obtain ⟨a, ha⟩ := h3
  exact Ideal.mem_span_pair.2 ⟨a, s1, by linear_combination ha⟩

noncomputable abbrev equivLocalizationAwayOne (S0 : Type u) [CommRing S0] : S0 ≃ₐ[S0] Localization.Away (1 : S0) :=
  IsLocalization.atOne S0 (Localization.Away (1 : S0))

noncomputable def localizationToQuotientMonomial : Localization.Away (1 : S0) →+* R ⧸ Ideal.span {monomial tR α} :=
  (toQuotientMonomial p α tb e0 tR e).comp (equivLocalizationAwayOne S0).symm.toRingEquiv.toRingHom

theorem localizationToQuotientMonomial_algebraMap (s : S0) : localizationToQuotientMonomial p α tb e0 tR e (algebraMap S0 _ s) = toQuotientMonomial p α tb e0 tR e s := by
  simp only [localizationToQuotientMonomial, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes, Algebra.algebraMap_self,
    RingHom.id_apply]

theorem pMonomialIdeal_le_ker_localizationToQuotientMonomial (t0 : Fin n → S0) (ht0 : ∀ i, e0 (Ideal.Quotient.mk _ (t0 i)) = tb i) :
    pMonomialIdeal p t0 α ≤ RingHom.ker (localizationToQuotientMonomial p α tb e0 tR e) := by
  rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  refine ⟨?_, ?_⟩
  · show localizationToQuotientMonomial p α tb e0 tR e (p : Localization.Away (1 : S0)) = 0
    rw [← map_natCast (algebraMap S0 (Localization.Away (1 : S0))), localizationToQuotientMonomial_algebraMap, toQuotientMonomial_p_eq_zero]
  · show localizationToQuotientMonomial p α tb e0 tR e _ = 0
    rw [localizationToQuotientMonomial_algebraMap, toQuotientMonomial_monomial_eq_zero p α tb e0 tR e t0 ht0]

noncomputable def completedRingToQuotient (t0 : Fin n → S0) (ht0 : ∀ i, e0 (Ideal.Quotient.mk _ (t0 i)) = tb i) :
    CompletedCoordRing p t0 α →+* R ⧸ Ideal.span {monomial tR α} :=
  (Ideal.Quotient.lift (pMonomialIdeal p t0 α) (localizationToQuotientMonomial p α tb e0 tR e) (fun a ha => pMonomialIdeal_le_ker_localizationToQuotientMonomial p α tb e0 tR e t0 ht0 ha)).comp
    (AdicCompletion.evalOneₐ (pMonomialIdeal p t0 α)).toRingHom

theorem completedRingToQuotient_algebraMap (t0 : Fin n → S0) (ht0 : ∀ i, e0 (Ideal.Quotient.mk _ (t0 i)) = tb i)
    (l : Localization.Away (1 : S0)) :
    completedRingToQuotient p α tb e0 tR e t0 ht0 (algebraMap _ (CompletedCoordRing p t0 α) l) = localizationToQuotientMonomial p α tb e0 tR e l := by
  have h := congrArg (fun f => f l) (AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk (pMonomialIdeal p t0 α))
  simp only [RingHom.comp_apply] at h
  simp only [completedRingToQuotient, RingHom.comp_apply, h]
  exact Ideal.Quotient.lift_mk _ _ _

theorem completedRingToQuotient_surjective (t0 : Fin n → S0) (ht0 : ∀ i, e0 (Ideal.Quotient.mk _ (t0 i)) = tb i) :
    Function.Surjective (completedRingToQuotient p α tb e0 tR e t0 ht0) := by
  intro a
  obtain ⟨s, rfl⟩ := toQuotientMonomial_surjective p α tb e0 tR e a
  exact ⟨algebraMap _ _ (algebraMap S0 _ s), by rw [completedRingToQuotient_algebraMap, localizationToQuotientMonomial_algebraMap]⟩

theorem completedRingToQuotient_completedCoord (t0 : Fin n → S0) (ht0 : ∀ i, e0 (Ideal.Quotient.mk _ (t0 i)) = tb i)
    (he : ∀ i, e (Ideal.Quotient.mk _ (tb i)) = Ideal.Quotient.mk _ (tR i)) (i : Fin n) :
    completedRingToQuotient p α tb e0 tR e t0 ht0 (completedCoord p t0 α i) = Ideal.Quotient.mk _ (tR i) := by
  rw [completedCoord, completedRingToQuotient_algebraMap, localizationToQuotientMonomial_algebraMap]
  simp only [toQuotientMonomial, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, ht0, he]

theorem mem_span_of_completedRingToQuotient_eq_zero (t0 : Fin n → S0) (ht0 : ∀ i, e0 (Ideal.Quotient.mk _ (t0 i)) = tb i) (s : CompletedCoordRing p t0 α)
    (hs : completedRingToQuotient p α tb e0 tR e t0 ht0 s = 0) : s ∈ Ideal.span {(p : CompletedCoordRing p t0 α), monomial (completedCoord p t0 α) α} := by
  rw [← map_pMonomialIdeal_completedCoordRing]
  obtain ⟨l, hl⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ (pMonomialIdeal p t0 α) s)
  have hψ : localizationToQuotientMonomial p α tb e0 tR e l = 0 := by
    simp only [completedRingToQuotient, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← hl,
      Ideal.Quotient.lift_mk] at hs
    exact hs
  have hl0 : l ∈ pMonomialIdeal p t0 α := by
    have h0 := mem_span_of_toQuotientMonomial_eq_zero p α tb e0 tR e t0 ht0 ((equivLocalizationAwayOne S0).symm l) hψ
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h0
    have := congrArg (equivLocalizationAwayOne S0) hab
    rw [AlgEquiv.apply_symm_apply] at this
    have hsig : ∀ s : S0, equivLocalizationAwayOne S0 s = algebraMap S0 _ s := fun s => by simpa using (equivLocalizationAwayOne S0).commutes s
    rw [← this, map_add, map_mul, map_mul, map_natCast, hsig (monomial t0 α)]
    exact Ideal.mem_span_pair.2 ⟨_, _, rfl⟩
  have hk : s - algebraMap _ (CompletedCoordRing p t0 α) l ∈ (pMonomialIdeal p t0 α).map (algebraMap _ (CompletedCoordRing p t0 α)) := by
    rw [← AdicCompletion.ker_evalOneₐ_eq_map _ (pMonomialIdeal_fg p t0 α), RingHom.mem_ker, map_sub]
    have h := congrArg (fun f => f l) (AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk (pMonomialIdeal p t0 α))
    simp only [RingHom.comp_apply] at h
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at h ⊢
    rw [h, ← hl, sub_self]
  have := Ideal.add_mem _ hk (Ideal.mem_map_of_mem (algebraMap _ (CompletedCoordRing p t0 α)) hl0)
  rwa [sub_add_cancel] at this

end
end CompletedCoordinateChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
