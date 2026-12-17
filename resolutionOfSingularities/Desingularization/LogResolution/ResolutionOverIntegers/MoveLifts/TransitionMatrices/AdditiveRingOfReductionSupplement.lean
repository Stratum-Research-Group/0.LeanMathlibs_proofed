import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.AdditiveRingOfReduction
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.NaturalLiftsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ReductionToTorsorRing
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ReductionToTorsorRingSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.UnitLocalizationDomain
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.UnitLocalizationDomainSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.UniversalShiftRing
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.UniversalToQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.AdditiveRingOfReductionSupplement
section

open MvPolynomial

universe u w

section

variable {p : ℕ} [Fact p.Prime] {n nB r' : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.isUnit_torsorVar_inl_of_mem_logCoords (Ch : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (i : Fin n) (hi : i ∈ Ch.xs) : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.torsorVar (p := p) (r' := r') Ch (Sum.inl i)) := by
  have hu := IsLocalization.Away.algebraMap_isUnit (S := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p Ch r')
    ((∏ i ∈ Ch.xs, X (Sum.inl i)) * ∏ e : Fin r', X (Sum.inr e) : MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p Ch))
  have hd : (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p Ch)) ∣
      (∏ i ∈ Ch.xs, X (Sum.inl i)) * ∏ e : Fin r', X (Sum.inr e) :=
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hi) _
  exact isUnit_of_dvd_unit (map_dvd (algebraMap _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p Ch r')) hd) hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.isUnit_torsorVar_inr (Ch : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (e : Fin r') : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.torsorVar (p := p) (r' := r') Ch (Sum.inr e)) := by
  have hu := IsLocalization.Away.algebraMap_isUnit (S := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p Ch r')
    ((∏ i ∈ Ch.xs, X (Sum.inl i)) * ∏ e : Fin r', X (Sum.inr e) : MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p Ch))
  have hd : (X (Sum.inr e) : MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p Ch)) ∣
      (∏ i ∈ Ch.xs, X (Sum.inl i)) * ∏ e : Fin r', X (Sum.inr e) :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ e)) _
  exact isUnit_of_dvd_unit (map_dvd (algebraMap _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p Ch r')) hd) hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.isUnit_algebraMap_X_of_isUnit_torsorVar (Ch : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τL : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.LocalTorsorMap p Ch r' nB) (k : Fin n ⊕ Fin r') (hk : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.torsorVar (p := p) (r' := r') Ch k)) :
    IsUnit (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modPPolyRing p n r' nB S) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.unitLocalization Ch τL) (X (Sum.inl k))) := by
  have hm : (X (Sum.inl k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modPPolyRing p n r' nB S) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.unitPreimageSubmonoid Ch τL := by
    refine Submonoid.mem_comap.2 ((IsUnit.mem_submonoid_iff _).2 ?_)
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.polyToUniversal Ch τL (X (Sum.inl k)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.basePointToUniversal Ch τL (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.torsorVar Ch k) := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.polyToUniversal]
    rw [this]; exact hk.map _
  exact IsLocalization.map_units (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.unitLocalization Ch τL) (⟨_, hm⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.unitPreimageSubmonoid Ch τL)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.additiveRingOfReduction_of_identityPrinciple {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n nB r' : ℕ) (S : Type w) [CommRing S] (hR4 : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.IdentityPrinciple.{u, w, w} V) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.AdditiveRingOfReduction V n nB r' S := by
  intro hAC hSF Ch hSp hxs τL hADD D _ e₁ e₂ e₃ h12 h13 hb
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.comp_comap_eq_of_universal τL.h τL.tau ?_ D e₁ e₂ e₃ h12 h13 hb
  rcases subsingleton_or_nontrivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalRing τL.h τL.tau) with hU0 | hU0
  · exact RingHom.ext fun _ => Subsingleton.elim _ _
  haveI : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modP p S) := hSp
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.isDomain_unitLocalization Ch τL
  haveI : CharP (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modP p S) p := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.charP_modP (p := p) (S := S)
  letI : Algebra (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modP p S) := ZMod.algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modP p S) p
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.essFiniteType_unitLocalization Ch τL
  let g₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p Ch r' →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.quotientByEquation Ch τL := (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalToQuotient Ch τL).comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.tauToUniversal τL.h τL.tau).comp τL.tau)
  let g₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p Ch r' →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.quotientByEquation Ch τL := (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalToQuotient Ch τL).comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.shiftToUniversal τL.h τL.tau).comp τL.tau)
  have key : g₁ = g₂ := by
    refine hR4 hSF (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.unitLocalization Ch τL) (fun i : Ch.xs => _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.coordInLocalization Ch τL i.1) (fun i => Ch.α i.1)
      (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.prime_or_isUnit_coordInLocalization Ch τL i.1 (hxs i.1 i.2)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.monomialEquation_ne_zero Ch τL) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p Ch r') g₁ g₂ ?_
    intro φ hφ0 hφ1 a c₁ c₂ hc₁ hc₂
    change φ c₁ - φ c₂ ∈ Ideal.span {φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.monomialEquation Ch τL)}
    let lam : Fin n ⊕ Fin r' → O := fun k => φ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modPPolyRing p n r' nB S) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.unitLocalization Ch τL) (X (Sum.inl k)))
    have lam_inl : ∀ i ∈ Ch.xs, IsUnit (lam (Sum.inl i)) :=
      fun i hi => (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.isUnit_algebraMap_X_of_isUnit_torsorVar Ch τL _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.isUnit_torsorVar_inl_of_mem_logCoords Ch i hi)).map φ
    have lam_inr : ∀ e, IsUnit (lam (Sum.inr e)) := fun e => (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.isUnit_algebraMap_X_of_isUnit_torsorVar Ch τL _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.isUnit_torsorVar_inr Ch e)).map φ
    let τS : S →+* O := φ.comp ((algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modPPolyRing p n r' nB S) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.unitLocalization Ch τL)).comp
      ((MvPolynomial.C).comp (Ideal.Quotient.mk (Ideal.span {(p : S)}))))
    have hxal : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer Ch τS = φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.monomialEquation Ch τL) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.monomialEquation, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.prod_logCoords_eq_prod Ch (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.coordInLocalization Ch τL i), map_prod]
      simp only [map_pow]; rfl
    obtain ⟨j, hj, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) n S Ch τS
    have hlift := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V n S Ch τS j ⟨by rw [hxal]; exact hφ0, by rw [hxal]; exact hφ1⟩ hj).1
    let τ₀ : Fin n → O := fun i => τS (Ch.coord i)
    let ξ : Fin n → O := fun i => lam (Sum.inl i) * τ₀ i
    let ξe : Fin r' → O := fun e => lam (Sum.inr e)
    let β : Fin nB → O := fun b => φ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modPPolyRing p n r' nB S) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.unitLocalization Ch τL) (X (Sum.inr (Sum.inl b))))
    let β' : Fin nB → O := fun b => φ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modPPolyRing p n r' nB S) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.unitLocalization Ch τL) (X (Sum.inr (Sum.inr b))))
    let Lam : O := ∏ i : Ch.xs, lam (Sum.inl i.1) ^ Ch.α i.1
    have hLamu : IsUnit Lam :=
      Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one (fun i _ => (lam_inl i.1 i.2).pow _)
    have hvarpi : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial Ch ξ = Lam * φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.monomialEquation Ch τL) := by
      rw [← hxal]
      show ∏ i, (lam (Sum.inl i) * τS (Ch.coord i)) ^ Ch.α i =
        (∏ i : Ch.xs, lam (Sum.inl i.1) ^ Ch.α i.1) * ∏ i, τS (Ch.coord i) ^ Ch.α i
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.prod_logCoords_eq_prod Ch (fun i => lam (Sum.inl i)), ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => mul_pow _ _ _
    have hff_mem : φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.monomialEquation Ch τL) ∈ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial Ch ξ} := by
      obtain ⟨w, hw⟩ := hLamu.exists_left_inv
      exact Ideal.mem_span_singleton'.2 ⟨w, by rw [hvarpi, ← mul_assoc, hw, one_mul]⟩
    let Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.quotientByEquation Ch τL →+* O ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial Ch ξ} :=
      Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp φ) (fun x hx => by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
        rw [RingHom.comp_apply, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 hff_mem, mul_zero])
    have Φ_mk : ∀ c, Φ (Ideal.Quotient.mk _ c) = Ideal.Quotient.mk _ (φ c) := fun c => Ideal.Quotient.lift_mk _ _ _
    have Φ_kap : ∀ q, Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.polyToQuotient Ch τL q) = Ideal.Quotient.mk _ (φ (algebraMap _ _ q)) := fun q => Φ_mk _
    let ρ₁ := Φ.comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalToQuotient Ch τL).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.projToUniversal τL.h τL.tau))
    let ρ₂ := Φ.comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalToQuotient Ch τL).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.tauToUniversal τL.h τL.tau))
    let ρ₃ := Φ.comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalToQuotient Ch τL).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.shiftToUniversal τL.h τL.tau))
    let ρ := ρ₁.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.toBasicOpen τL)
    have hAdm : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsAdmissible V Ch τ₀ ξ := fun i hi => by
      show V.v (lam (Sum.inl i) * τS (Ch.coord i)) = V.v (τS (Ch.coord i))
      rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.v_eq_one_of_isUnit V (lam_inl i hi), one_mul]
    have hRed : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsReduction Ch j ξ ξe (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial Ch ξ) ρ := by
      refine ⟨fun s => ?_, fun i hi => ⟨lam (Sum.inl i), ?_, ?_⟩, fun e => ?_⟩
      · have := RingHom.congr_fun hj.1 s
        simp only [RingHom.comp_apply] at this
        rw [this]
        show Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalToQuotient Ch τL (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.projToUniversal τL.h τL.tau (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.toAway τL.h (MvPolynomial.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ofChartRing (p := p) (r' := r') Ch s))))) = _
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalToQuotient_projToUniversal_toAway_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.torsorRingToQuotient_ofChartRing, Φ_kap]; rfl
      · have := RingHom.congr_fun hj.1 (Ch.coord i)
        simp only [RingHom.comp_apply] at this
        rw [this]
      · show Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalToQuotient Ch τL (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.projToUniversal τL.h τL.tau (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.toAway τL.h (MvPolynomial.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.torsorVar (p := p) Ch (Sum.inl i)))))) = _
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalToQuotient_projToUniversal_toAway_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.torsorRingToQuotient_torsorVar, Φ_kap]
      · show Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalToQuotient Ch τL (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.projToUniversal τL.h τL.tau (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.toAway τL.h (MvPolynomial.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.torsorVar (p := p) Ch (Sum.inr e)))))) = _
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalToQuotient_projToUniversal_toAway_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.torsorRingToQuotient_torsorVar, Φ_kap]
    have hOm1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsBasicOpenPointOver τL ρ β ρ₁ := by
      refine ⟨fun e => rfl, fun b => ?_⟩
      show Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalToQuotient Ch τL (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.projToUniversal τL.h τL.tau (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.toAway τL.h (X b)))) = _
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalToQuotient_projToUniversal_toAway_X, Φ_kap]
    have hOm2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsBasicOpenPointOver τL (ρ₁.comp τL.tau) β' ρ₂ := by
      refine ⟨fun e => ?_, fun b => ?_⟩
      · show Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalToQuotient Ch τL (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.tauToUniversal τL.h τL.tau (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.toAway τL.h (MvPolynomial.C e)))) = _
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.tauToUniversal_toAway_C]; rfl
      · show Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalToQuotient Ch τL (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.tauToUniversal τL.h τL.tau (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.toAway τL.h (X b)))) = _
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.tauToUniversal_toAway_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalToQuotient_toUniversal_X, Φ_kap]
    have hOm3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsBasicOpenPointOver τL ρ (β + β') ρ₃ := by
      refine ⟨fun e => ?_, fun b => ?_⟩
      · show Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalToQuotient Ch τL (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.shiftToUniversal τL.h τL.tau (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.toAway τL.h (MvPolynomial.C e)))) = _
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.shiftToUniversal_toAway_C]; rfl
      · show Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalToQuotient Ch τL (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.shiftToUniversal τL.h τL.tau (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.toAway τL.h (X b)))) = _
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.shiftToUniversal_toAway_X, RingHom.map_add, RingHom.map_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalToQuotient_projToUniversal_toAway_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalToQuotient_toUniversal_X, Φ_kap, Φ_kap, Pi.add_apply, RingHom.map_add]
    have hA := hADD hAC j τ₀ ξ ξe β β' ρ ρ₁ ρ₂ ρ₃ hlift hAdm (fun e => _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.v_eq_one_of_isUnit V (lam_inr e))
      (fun b => V.le_one _) (fun b => V.le_one _) hRed hOm1 hOm2 hOm3
    have h1 : Φ (g₁ a) = Φ (g₂ a) := RingHom.congr_fun hA a
    have e1 : Φ (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.monomialEquation Ch τL}) c₁) = Φ (g₁ a) := congrArg Φ hc₁
    have e2 : Φ (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.monomialEquation Ch τL}) c₂) = Φ (g₂ a) := congrArg Φ hc₂
    rw [← e1, ← e2, Φ_mk, Φ_mk, Ideal.Quotient.eq] at h1
    have hle : Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial Ch ξ} ≤ Ideal.span {φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.monomialEquation Ch τL)} :=
      Ideal.span_singleton_le_span_singleton.2 ⟨Lam, by rw [hvarpi, mul_comm]⟩
    exact hle h1
  refine RingHom.ext fun a => _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalToQuotient_injective Ch τL ?_
  exact RingHom.congr_fun key a

end

end Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.AdditiveRingOfReductionSupplement
