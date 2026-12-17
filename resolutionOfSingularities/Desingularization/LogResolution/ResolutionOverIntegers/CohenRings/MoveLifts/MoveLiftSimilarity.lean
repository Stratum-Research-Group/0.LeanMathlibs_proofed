import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ReductionEqOfFactor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NearIffReductionEq
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace MoveBallIsometry

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal MvPolynomial

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S] {r' nB : ℕ} {SB : Type w'} [CommRing SB]

theorem exists_isLift_isSimilar_of_isMoveLift (V : PerfectCompleteValuation p O) (hAC : MonicPolynomialsHaveRoots V) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {l : ℕ}
    (B : BaseLogLift p CB l C) (N : ℕ) (τL : LocalTranslation p C r' nB) (hinv : ExistsNegInvolution τL) (hPT : MoveIsPointWithReduction V B N τL)
    {jP : S →+* WittVector p O} {τP : Fin n → O} (hLiftP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C jP τP)
    {β : Fin nB → O} (hβ : ∀ b, V.v (β b) < 1)
    {ρP : TorsorCoordRing p C r' →+* O ⧸ Ideal.span {admissibleMonomial C τP}} (hRP : IsReduction C jP τP (fun _ => 1) (admissibleMonomial C τP) ρP)
    {ρBP : Localization.Away τL.h →+* O ⧸ Ideal.span {admissibleMonomial C τP}} (hOP : IsMovePoint τL ρP β ρBP)
    {jQ : S →+* WittVector p O} {τQ : Fin n → O} (hLQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C jQ τQ) (hAQ : IsAdmissible V C τQ τP)
    (hRQ : IsReduction C jQ τP (fun _ => 1) (admissibleMonomial C τP) (ρBP.comp τL.tau))
    {jQ' : S →+* WittVector p O} {τQ' : Fin n → O} (hLQ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C jQ' τQ') {ϖ : O}
    (hπϖ : V.v (admissibleMonomial C τP) ≤ V.v ϖ) (hϖ1 : V.v ϖ < 1) (hQQ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C jQ jQ' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C jQ jQ' ≤ V.v ϖ)
    {jβ : SB →+* WittVector p O} (hmove : IsMoveLift V CB N (jQ'.comp B.L.Φ) (-β) jβ) (hdist : IsDistinguished V (jβ (CB.definingEquation p))) :
    ∃ (jP' : S →+* WittVector p O) (τP' : Fin n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C jP' τP' ∧ IsAdmissible V C τP' τP ∧
      IsSimilar V CB N jβ (jP'.comp B.L.Φ) (fun a => jQ' (B.v a)) (fun a => jP' (B.v a)) (V.v (∏ i, τQ' i ^ C.α i)) ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C jP jP' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C jP jP' ≤ V.v ϖ := by
  have hAPP : IsAdmissible V C τP τP := fun _ _ => rfl
  have hπQ : V.v (∏ i, τQ i ^ C.α i) ≤ V.v ϖ := by rw [NearIffReductionEq.v_prod_pow_exponent_eq_of_isAdmissible V C hAPP hAQ]; exact hπϖ
  obtain ⟨hAQ', hE⟩ := (nearIffReductionEq V n S hAC C jQ jQ' τQ τQ' τP ϖ hLQ hLQ' hAQ hπQ hϖ1).1 hQQ'
  have hdiv : Ideal.span {admissibleMonomial C τP} ≤ Ideal.span {ϖ} :=
    Ideal.span_singleton_le_span_singleton.2 (V.dvd_of_le _ _ hπϖ)
  set q := Ideal.Quotient.factor hdiv with hq
  obtain ⟨ρQ', hRQ', hUQ'⟩ := exists_isReduction V C (r' := r') (fun _ => 1) hLQ' hAQ' (fun _ => map_one _)
    (fun i => ρBP (τL.tau (algebraMap _ _ (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)))))
  have hcong : q.comp (ρBP.comp τL.tau) = q.comp ρQ' :=
    comp_factor_eq_of_reductionEq V C hdiv hLQ hRQ hRQ' hE (fun i hi => by rw [hUQ' i hi]; rfl)
  have hβ' : ∀ b, V.v ((-β) b) < 1 := fun b => by rw [Pi.neg_apply, Valuation.map_neg]; exact hβ b
  obtain ⟨ρB', hOB'⟩ := exists_isMovePoint V τL ρQ' (-β) hβ'
  obtain ⟨jP', τP', hLP', hSim, hAP', hRP'⟩ := hPT hAC jQ' τQ' τP (fun _ => 1) (-β) ρQ' ρB' hLQ' hAQ'
    (fun _ => map_one _) (fun b => (hβ' b).le) hRQ' hOB' jβ hmove hdist
  obtain ⟨h₁, -, h₁0, r, ι, hr, hιC, hιX, hιι⟩ := hinv
  have hu1 := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.isUnit_eval₂Hom_of_constantCoeff_eq_one V ϖ (q.comp ρP) β hβ h₁ h₁0
  set E₁ : Localization.Away h₁ →+* O ⧸ Ideal.span {ϖ} := IsLocalization.Away.lift h₁ hu1 with hE₁
  have hE₁aM : ∀ x, E₁ (algebraMap _ (Localization.Away h₁) x) =
      eval₂Hom (q.comp ρP) (fun b => Ideal.Quotient.mk (Ideal.span {ϖ}) (β b)) x :=
    fun x => IsLocalization.Away.lift_eq h₁ hu1 x
  have hrC : ∀ x, r (algebraMap _ (Localization.Away τL.h) x) = algebraMap _ (Localization.Away h₁) x :=
    fun x => RingHom.congr_fun hr x
  have hE₁r : E₁.comp r = q.comp ρBP := by
    apply IsLocalization.ringHom_ext (Submonoid.powers τL.h)
    apply MvPolynomial.ringHom_ext
    · intro e
      simp only [RingHom.comp_apply, hrC, hE₁aM, coe_eval₂Hom, eval₂_C]
      rw [hOP.1 e]
    · intro b
      simp only [RingHom.comp_apply, hrC, hE₁aM, coe_eval₂Hom, eval₂_X]
      rw [hOP.2 b, hq, Ideal.Quotient.factor_mk]
  have hB' : q.comp ρB' = (E₁.comp ι).comp r := by
    apply IsLocalization.ringHom_ext (Submonoid.powers τL.h)
    apply MvPolynomial.ringHom_ext
    · intro e
      simp only [RingHom.comp_apply, hrC]
      rw [hOB'.1 e, hιC e, ← RingHom.comp_apply E₁ r, hE₁r]
      exact (RingHom.congr_fun hcong e).symm
    · intro b
      simp only [RingHom.comp_apply, hrC]
      rw [hOB'.2 b, hιX b, RingHom.map_neg, hE₁aM, hq, Ideal.Quotient.factor_mk]
      simp
  have hback : q.comp ρP = q.comp (ρB'.comp τL.tau) := by
    ext e
    have h2 := RingHom.congr_fun hιι (algebraMap _ (Localization.Away h₁) (MvPolynomial.C e : MvPolynomial (Fin nB) (TorsorCoordRing p C r')))
    simp only [RingHom.comp_apply, RingHom.id_apply] at h2
    rw [hιC e] at h2
    have h3 := RingHom.congr_fun hB' (τL.tau e)
    simp only [RingHom.comp_apply] at h3 ⊢
    rw [h3, h2, hE₁aM]
    simp
  have hE' : ReductionEq C jP jP' ϖ := reductionEq_of_comp_factor_eq V C hdiv hLP' hAP' hRP hRP' hback
  have hπP : V.v (∏ i, τP i ^ C.α i) ≤ V.v ϖ := hπϖ
  exact ⟨jP', τP', hLP', hAP', hSim, (nearIffReductionEq V n S hAC C jP jP' τP τP' τP ϖ hLiftP hLP' hAPP hπP hϖ1).2 ⟨hAP', hE'⟩⟩

end MoveBallIsometry

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
