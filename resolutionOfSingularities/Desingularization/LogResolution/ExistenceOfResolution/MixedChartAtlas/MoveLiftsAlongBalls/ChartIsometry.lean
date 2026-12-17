import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.EqualReductions
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.BasicOpenPointOver
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.BasicOpenPointOverSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductionsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TeichmullerUntiltNormSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ThetaReductionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.ChartIsometry
section

section

open NNReal MvPolynomial

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S] {r' nB : ℕ} {SB : Type w'} [CommRing SB]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.isometry_on_chart (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {l : ℕ}
    (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C) (N : ℕ) (τL : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.LocalTorsorMap p C r' nB) (hinv : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.HasInvolution τL) (hPT : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TransportsPoints V B N τL)
    {jP : S →+* WittVector p O} {τP : Fin n → O} (hLP : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C jP τP)
    {β : Fin nB → O} (hβ : ∀ b, V.v (β b) < 1)
    {ρP : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r' →+* O ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C τP}} (hRP : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsReduction C jP τP (fun _ => 1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C τP) ρP)
    {ρBP : Localization.Away τL.h →+* O ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C τP}} (hOP : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsBasicOpenPointOver τL ρP β ρBP)
    {jQ : S →+* WittVector p O} {τQ : Fin n → O} (hLQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C jQ τQ) (hAQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsAdmissible V C τQ τP)
    (hRQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsReduction C jQ τP (fun _ => 1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C τP) (ρBP.comp τL.tau))
    {jQ' : S →+* WittVector p O} {τQ' : Fin n → O} (hLQ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C jQ' τQ') {ϖ : O}
    (hπϖ : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C τP) ≤ V.v ϖ) (hϖ1 : V.v ϖ < 1) (hQQ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V jQ jQ' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C jQ jQ' ≤ V.v ϖ)
    {jβ : SB →+* WittVector p O} (hmove : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsMoveLift V CB N (jQ'.comp B.L.Φ) (-β) jβ) (hdist : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (jβ (CB.equation p))) :
    ∃ (jP' : S →+* WittVector p O) (τP' : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C jP' τP' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsAdmissible V C τP' τP ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsNear V CB N jβ (jP'.comp B.L.Φ) (fun a => jQ' (B.v a)) (fun a => jP' (B.v a)) (V.v (∏ i, τQ' i ^ C.α i)) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V jP jP' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C jP jP' ≤ V.v ϖ := by
  have hAPP : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsAdmissible V C τP τP := fun _ _ => rfl
  have hπQ : V.v (∏ i, τQ i ^ C.α i) ≤ V.v ϖ := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.v_prod_pow_exponent_eq_of_isAdmissible V C hAPP hAQ]; exact hπϖ
  obtain ⟨hAQ', hE⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.chartDist_le_iff_equal_reductions V n S hAC C jQ jQ' τQ τQ' τP ϖ hLQ hLQ' hAQ hπQ hϖ1).1 hQQ'
  have hdiv : Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C τP} ≤ Ideal.span {ϖ} :=
    Ideal.span_singleton_le_span_singleton.2 (V.dvd_of_le _ _ hπϖ)
  set q := Ideal.Quotient.factor hdiv with hq
  obtain ⟨ρQ', hRQ', hUQ'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.exists_isReduction V C (r' := r') (fun _ => 1) hLQ' hAQ' (fun _ => map_one _)
    (fun i => ρBP (τL.tau (algebraMap _ _ (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)))))
  have hcong : q.comp (ρBP.comp τL.tau) = q.comp ρQ' :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.reduction_congr V C hdiv hLQ hRQ hRQ' hE (fun i hi => by rw [hUQ' i hi]; rfl)
  have hβ' : ∀ b, V.v ((-β) b) < 1 := fun b => by rw [Pi.neg_apply, Valuation.map_neg]; exact hβ b
  obtain ⟨ρB', hOB'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.exists_isBasicOpenPointOver V τL ρQ' (-β) hβ'
  obtain ⟨jP', τP', hLP', hSim, hAP', hRP'⟩ := hPT hAC jQ' τQ' τP (fun _ => 1) (-β) ρQ' ρB' hLQ' hAQ'
    (fun _ => map_one _) (fun b => (hβ' b).le) hRQ' hOB' jβ hmove hdist
  obtain ⟨h₁, -, h₁0, r, ι, hr, hιC, hιX, hιι⟩ := hinv
  have hu1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.isUnit_eval₂Hom_of_constantCoeff_eq_one V ϖ (q.comp ρP) β hβ h₁ h₁0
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
      rw [hOB'.2 b, hιX b, map_neg, hE₁aM, hq, Ideal.Quotient.factor_mk]
      simp
  have hback : q.comp ρP = q.comp (ρB'.comp τL.tau) := by
    ext e
    have h2 := RingHom.congr_fun hιι (algebraMap _ (Localization.Away h₁) (MvPolynomial.C e : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r')))
    simp only [RingHom.comp_apply, RingHom.id_apply] at h2
    rw [hιC e] at h2
    have h3 := RingHom.congr_fun hB' (τL.tau e)
    simp only [RingHom.comp_apply] at h3 ⊢
    rw [h3, h2, hE₁aM]
    simp
  have hE' : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.HasEqualReductions C jP jP' ϖ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.hasEqualReductions_of V C hdiv hLP' hAP' hRP hRP' hback
  have hπP : V.v (∏ i, τP i ^ C.α i) ≤ V.v ϖ := hπϖ
  exact ⟨jP', τP', hLP', hAP', hSim, (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.chartDist_le_iff_equal_reductions V n S hAC C jP jP' τP τP' τP ϖ hLP hLP' hAPP hπP hϖ1).2 ⟨hAP', hE'⟩⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.ChartIsometry
