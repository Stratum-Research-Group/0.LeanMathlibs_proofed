import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.AdditivityRingPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.AdditiveRingOfReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.NaturalLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing

universe u w

open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing (extraVarRing toAway evalShift evalTau shiftMulTauEval universalRing toUniversal projToUniversal shiftToUniversal tauToUniversal modP PolyVars modPPolyRing comp_comap_eq_of_universal v_eq_one_of_isUnit tauToUniversal_toAway_C tauToUniversal_toAway_X shiftToUniversal_toAway_C shiftToUniversal_toAway_X)
namespace UniversalQuotientRing

variable {p : ℕ} [Fact p.Prime] {n nB r' : ℕ} {S : Type w} [CommRing S]

theorem isUnit_torsorVar_inl (Ch : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (i : Fin n) (hi : i ∈ Ch.xs) : IsUnit (torsorVar (p := p) (r' := r') Ch (Sum.inl i)) := by
  have hu := IsLocalization.Away.algebraMap_isUnit (S := TorsorCoordRing p Ch r')
    ((∏ i ∈ Ch.xs, X (Sum.inl i)) * ∏ e : Fin r', X (Sum.inr e) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p Ch))
  have hd : (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p Ch)) ∣
      (∏ i ∈ Ch.xs, X (Sum.inl i)) * ∏ e : Fin r', X (Sum.inr e) :=
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hi) _
  exact isUnit_of_dvd_unit (map_dvd (algebraMap _ (TorsorCoordRing p Ch r')) hd) hu

theorem isUnit_torsorVar_inr (Ch : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (e : Fin r') : IsUnit (torsorVar (p := p) (r' := r') Ch (Sum.inr e)) := by
  have hu := IsLocalization.Away.algebraMap_isUnit (S := TorsorCoordRing p Ch r')
    ((∏ i ∈ Ch.xs, X (Sum.inl i)) * ∏ e : Fin r', X (Sum.inr e) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p Ch))
  have hd : (X (Sum.inr e) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p Ch)) ∣
      (∏ i ∈ Ch.xs, X (Sum.inl i)) * ∏ e : Fin r', X (Sum.inr e) :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ e)) _
  exact isUnit_of_dvd_unit (map_dvd (algebraMap _ (TorsorCoordRing p Ch r')) hd) hu

theorem isUnit_algebraMap_X_of_isUnit_torsorVar (Ch : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τL : LocalTranslation p Ch r' nB) (k : Fin n ⊕ Fin r') (hk : IsUnit (torsorVar (p := p) (r' := r') Ch k)) :
    IsUnit (algebraMap (modPPolyRing p n r' nB S) (localizedRing Ch τL) (X (Sum.inl k))) := by
  have hm : (X (Sum.inl k) : modPPolyRing p n r' nB S) ∈ unitPreimageSubmonoid Ch τL := by
    refine Submonoid.mem_comap.2 ((IsUnit.mem_submonoid_iff _).2 ?_)
    have : polyToUniversal Ch τL (X (Sum.inl k)) = torsorRingToUniversal Ch τL (torsorVar Ch k) := by simp [polyToUniversal]
    rw [this]; exact hk.map _
  exact IsLocalization.map_units (localizedRing Ch τL) (⟨_, hm⟩ : unitPreimageSubmonoid Ch τL)

end UniversalQuotientRing

theorem additivityRing_of_additivityOnReductions {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) {κ : Type u} [Field κ] [CharP κ p] {n nB r' : ℕ} {S : Type u} [CommRing S] :
    MonicPolynomialsHaveRoots V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V κ → ∀ (Ch : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (kS : κ →+* QuotientPMonomial p Ch), kS.FiniteType →
    IsDomain (S ⧸ Ideal.span {(p : S)}) → (∀ i ∈ Ch.xs, IsDomain (S ⧸ Ideal.span {(p : S), Ch.coord i})) →
    ∀ τL : LocalTranslation p Ch r' nB, AdditivityOnReductions V τL → AdditivityRing τL := by
  intro hAC hSepFinite Ch kS hft hSp hxs τL hADD D _ e₁ e₂ e₃ h12 h13 hb
  refine comp_comap_eq_of_universal τL.h τL.tau ?_ D e₁ e₂ e₃ h12 h13 hb
  rcases subsingleton_or_nontrivial (universalRing τL.h τL.tau) with hU0 | hU0
  · exact RingHom.ext fun _ => Subsingleton.elim _ _
  haveI : IsDomain (modP p S) := hSp
  haveI := isDomain_localizedRing Ch τL
  let g₁ : TorsorCoordRing p Ch r' →+* quotientByMonomial Ch τL := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.universalToQuotient Ch τL).comp ((tauToUniversal τL.h τL.tau).comp τL.tau)
  let g₂ : TorsorCoordRing p Ch r' →+* quotientByMonomial Ch τL := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.universalToQuotient Ch τL).comp ((shiftToUniversal τL.h τL.tau).comp τL.tau)
  have key : g₁ = g₂ := by
    refine RingHom.ext fun a => ?_
    obtain ⟨c₁, hc₁⟩ := Ideal.Quotient.mk_surjective (g₁ a)
    obtain ⟨c₂, hc₂⟩ := Ideal.Quotient.mk_surjective (g₂ a)
    rw [← hc₁, ← hc₂, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine boundaryMonomial_dvd_of_forall_mem_span (V := V) Ch τL hSepFinite kS hft hxs _ fun φ hφ0 hφ1 => ?_
    rw [map_sub]
    let lam : Fin n ⊕ Fin r' → O := fun k => φ (algebraMap (modPPolyRing p n r' nB S) (localizedRing Ch τL) (X (Sum.inl k)))
    have lam_inl : ∀ i ∈ Ch.xs, IsUnit (lam (Sum.inl i)) :=
      fun i hi => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.isUnit_algebraMap_X_of_isUnit_torsorVar Ch τL _ (isUnit_torsorVar_inl Ch i hi)).map φ
    have lam_inr : ∀ e, IsUnit (lam (Sum.inr e)) := fun e => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.isUnit_algebraMap_X_of_isUnit_torsorVar Ch τL _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.isUnit_torsorVar_inr Ch e)).map φ
    let τS : S →+* O := φ.comp ((algebraMap (modPPolyRing p n r' nB S) (localizedRing Ch τL)).comp
      ((MvPolynomial.C).comp (Ideal.Quotient.mk (Ideal.span {(p : S)}))))
    have hxal : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt Ch τS = φ (boundaryMonomial Ch τL) := by
      rw [boundaryMonomial, prod_logCoords_pow_exponent Ch (fun i => coordinate Ch τL i), map_prod]
      simp only [map_pow]; rfl
    obtain ⟨j, hj, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsUniqueTeichmullerLift (p := p) (O := O) n S Ch τS
    have hlift := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.teichmullerLiftIsChartLift V n S Ch τS j ⟨by rw [hxal]; exact hφ0, by rw [hxal]; exact hφ1⟩ hj).1
    let τ₀ : Fin n → O := fun i => τS (Ch.coord i)
    let ξ : Fin n → O := fun i => lam (Sum.inl i) * τ₀ i
    let ξe : Fin r' → O := fun e => lam (Sum.inr e)
    let β : Fin nB → O := fun b => φ (algebraMap (modPPolyRing p n r' nB S) (localizedRing Ch τL) (X (Sum.inr (Sum.inl b))))
    let β' : Fin nB → O := fun b => φ (algebraMap (modPPolyRing p n r' nB S) (localizedRing Ch τL) (X (Sum.inr (Sum.inr b))))
    let Lam : O := ∏ i : Ch.xs, lam (Sum.inl i.1) ^ Ch.α i.1
    have hLamu : IsUnit Lam :=
      Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one (fun i _ => (lam_inl i.1 i.2).pow _)
    have hvarpi : admissibleMonomial Ch ξ = Lam * φ (boundaryMonomial Ch τL) := by
      rw [← hxal]
      show ∏ i, (lam (Sum.inl i) * τS (Ch.coord i)) ^ Ch.α i =
        (∏ i : Ch.xs, lam (Sum.inl i.1) ^ Ch.α i.1) * ∏ i, τS (Ch.coord i) ^ Ch.α i
      rw [prod_logCoords_pow_exponent Ch (fun i => lam (Sum.inl i)), ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => mul_pow _ _ _
    have hff_mem : φ (boundaryMonomial Ch τL) ∈ Ideal.span {admissibleMonomial Ch ξ} := by
      obtain ⟨w, hw⟩ := hLamu.exists_left_inv
      exact Ideal.mem_span_singleton'.2 ⟨w, by rw [hvarpi, ← mul_assoc, hw, one_mul]⟩
    let Φ : quotientByMonomial Ch τL →+* O ⧸ Ideal.span {admissibleMonomial Ch ξ} :=
      Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp φ) (fun x hx => by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
        rw [RingHom.comp_apply, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 hff_mem, mul_zero])
    have Φ_mk : ∀ c, Φ (Ideal.Quotient.mk _ c) = Ideal.Quotient.mk _ (φ c) := fun c => Ideal.Quotient.lift_mk _ _ _
    have Φ_kap : ∀ q, Φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.polyToQuotient Ch τL q) = Ideal.Quotient.mk _ (φ (algebraMap _ _ q)) := fun q => Φ_mk _
    let ρ₁ := Φ.comp ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.universalToQuotient Ch τL).comp (projToUniversal τL.h τL.tau))
    let ρ₂ := Φ.comp ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.universalToQuotient Ch τL).comp (tauToUniversal τL.h τL.tau))
    let ρ₃ := Φ.comp ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.universalToQuotient Ch τL).comp (shiftToUniversal τL.h τL.tau))
    let ρ := ρ₁.comp (structureMap τL)
    have hAdm : IsAdmissible V Ch τ₀ ξ := fun i hi => by
      show V.v (lam (Sum.inl i) * τS (Ch.coord i)) = V.v (τS (Ch.coord i))
      rw [map_mul, v_eq_one_of_isUnit V (lam_inl i hi), one_mul]
    have hRed : IsReduction Ch j ξ ξe (admissibleMonomial Ch ξ) ρ := by
      refine ⟨fun s => ?_, fun i hi => ⟨lam (Sum.inl i), ?_, ?_⟩, fun e => ?_⟩
      · have := RingHom.congr_fun hj.1 s
        simp only [RingHom.comp_apply] at this
        rw [this]
        show Φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.universalToQuotient Ch τL (projToUniversal τL.h τL.tau (toAway τL.h (MvPolynomial.C (ofChartRing (p := p) (r' := r') Ch s))))) = _
        rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.universalToQuotient_projToUniversal_toAway_C, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.torsorRingToQuotient_ofChartRing, Φ_kap]; rfl
      · have := RingHom.congr_fun hj.1 (Ch.coord i)
        simp only [RingHom.comp_apply] at this
        rw [this]
      · show Φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.universalToQuotient Ch τL (projToUniversal τL.h τL.tau (toAway τL.h (MvPolynomial.C (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.torsorVar (p := p) Ch (Sum.inl i)))))) = _
        rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.universalToQuotient_projToUniversal_toAway_C, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.torsorRingToQuotient_torsorVar, Φ_kap]
      · show Φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.universalToQuotient Ch τL (projToUniversal τL.h τL.tau (toAway τL.h (MvPolynomial.C (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.torsorVar (p := p) Ch (Sum.inr e)))))) = _
        rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.universalToQuotient_projToUniversal_toAway_C, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.torsorRingToQuotient_torsorVar, Φ_kap]
    have hOm1 : IsMovePoint τL ρ β ρ₁ := by
      refine ⟨fun e => rfl, fun b => ?_⟩
      show Φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.universalToQuotient Ch τL (projToUniversal τL.h τL.tau (toAway τL.h (X b)))) = _
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.universalToQuotient_projToUniversal_toAway_X, Φ_kap]
    have hOm2 : IsMovePoint τL (ρ₁.comp τL.tau) β' ρ₂ := by
      refine ⟨fun e => ?_, fun b => ?_⟩
      · show Φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.universalToQuotient Ch τL (tauToUniversal τL.h τL.tau (toAway τL.h (MvPolynomial.C e)))) = _
        rw [tauToUniversal_toAway_C]; rfl
      · show Φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.universalToQuotient Ch τL (tauToUniversal τL.h τL.tau (toAway τL.h (X b)))) = _
        rw [tauToUniversal_toAway_X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.universalToQuotient_toUniversal_X, Φ_kap]
    have hOm3 : IsMovePoint τL ρ (β + β') ρ₃ := by
      refine ⟨fun e => ?_, fun b => ?_⟩
      · show Φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.universalToQuotient Ch τL (shiftToUniversal τL.h τL.tau (toAway τL.h (MvPolynomial.C e)))) = _
        rw [shiftToUniversal_toAway_C]; rfl
      · show Φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.universalToQuotient Ch τL (shiftToUniversal τL.h τL.tau (toAway τL.h (X b)))) = _
        rw [shiftToUniversal_toAway_X, RingHom.map_add, RingHom.map_add, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.universalToQuotient_projToUniversal_toAway_X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.universalToQuotient_toUniversal_X, Φ_kap, Φ_kap, Pi.add_apply, RingHom.map_add]
    have hA := hADD hAC j τ₀ ξ ξe β β' ρ ρ₁ ρ₂ ρ₃ hlift hAdm (fun e => v_eq_one_of_isUnit V (lam_inr e))
      (fun b => V.le_one _) (fun b => V.le_one _) hRed hOm1 hOm2 hOm3
    have h1 : Φ (g₁ a) = Φ (g₂ a) := RingHom.congr_fun hA a
    have e1 : Φ (Ideal.Quotient.mk (Ideal.span {boundaryMonomial Ch τL}) c₁) = Φ (g₁ a) := congrArg Φ hc₁
    have e2 : Φ (Ideal.Quotient.mk (Ideal.span {boundaryMonomial Ch τL}) c₂) = Φ (g₂ a) := congrArg Φ hc₂
    rw [← e1, ← e2, Φ_mk, Φ_mk, Ideal.Quotient.eq] at h1
    have hle : Ideal.span {admissibleMonomial Ch ξ} ≤ Ideal.span {φ (boundaryMonomial Ch τL)} :=
      Ideal.span_singleton_le_span_singleton.2 ⟨Lam, by rw [hvarpi, mul_comm]⟩
    exact hle h1
  refine RingHom.ext fun a => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.universalToQuotient_injective Ch τL ?_
  exact RingHom.congr_fun key a

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
