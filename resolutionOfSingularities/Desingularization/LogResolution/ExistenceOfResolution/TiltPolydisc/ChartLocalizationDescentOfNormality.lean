import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryValuationConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterMatchingConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.ChartMaps
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.DescentDataAway
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.LocalizationMembership
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.NormalityOfRange
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.SpanAway
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.ThirdDescentCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.TiltPreimage
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.TranscendenceFacts
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.UntiltNormOfMonomials
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.LocalizedQuotientMap
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValueLeLiftsGivenEvalSeminorm.UntiltValuationLifts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartLocalizationDescentOfNormality
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.chartLocalizationDescent_of_transcendenceFacts_of_normalLocalization (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (M0 : Submonoid ℤ) [IsLocalization M0 Λ] (hDAF : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TrdegPreservedAtBoundaryPrime.{u} p) (hNL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalLocalizationIsPoint Λ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator V Λ kb := by
  intro hAC hF1 K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb hset _hsnc S' _ C' L Lb A' σ' z δ f₀ Del μ h1
  obtain ⟨hιbij, hιbbij, hftΛ, -, -, -, -, hred, hRC, -, -, hMP, -, -, -⟩ := hset
  obtain ⟨-, -, -, -, -, -, -, -, hzp, -, hFFz, -, -, -, -, -, -, -, -, -, ⟨hz', -, -⟩⟩ := h1.1.1
  haveI : Algebra.EssFiniteType ℤ S' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValueLeLiftsGivenEvalSeminorm.chart_essFiniteType_int C'
  haveI : IsNoetherianRing S' := Algebra.EssFiniteType.isNoetherianRing ℤ S'
  haveI := hzp
  haveI := hz'
  obtain ⟨h₁, hh₁, hkill₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.exists_mul_mem_of_forall_exists (RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C'.equation p) z)) (Ideal.span {C'.equation p}) z
    (fun y hy => (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.localizedQuotient_eq_zero_iff (C'.equation p) z hFFz y).1 hy)
  have hkill : ∀ a m : S', m ∉ z → m * a ∈ Ideal.span {C'.equation p} → h₁ * a ∈ Ideal.span {C'.equation p} :=
    fun a m hm hma => hkill₁ a ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.localizedQuotient_eq_zero_iff (C'.equation p) z hFFz a).2 ⟨m, hm, hma⟩)
  obtain ⟨S₁, iR₁, iA₁, iL₁, C₁, L₁, Lb₁, A₁, σ₁, hrel₁, -, -, -, hS₁⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.exists_localizationAway_descentData V D Tb Rb C' L Lb A' σ' z δ f₀ Del μ h1 h₁ hh₁
  set z₁ := z.map (algebraMap S' S₁)
  obtain ⟨hDP₁, hxα₁⟩ := hS₁.1
  obtain ⟨-, -, -, -, hsurj₁, hker₁, hι₁, ⟨algΛ₁, hft₁, hcomp₁⟩, hzp₁, hpz₁, hFFz₁, -, -, -, hδ₁, hspanT₁,
    hspanf₁, -, -, -, ⟨hz₁', hreg₁, hrsp₁⟩⟩ := hDP₁
  haveI := hzp₁
  haveI := hz₁'
  haveI := hreg₁
  have hF₁ : C₁.equation p = algebraMap S' S₁ (C'.equation p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.equation_eq_map hrel₁
  have hDom : ∀ y, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C₁.equation p) z₁ y = 0 → y ∈ Ideal.span {C₁.equation p} := fun y hy => by
    obtain ⟨m₁, hm₁, hmy⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.localizedQuotient_eq_zero_iff (C₁.equation p) z₁ hFFz₁ y).1 hy
    rw [hF₁] at hmy ⊢
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_span_of_mul_mem_away h₁ z hh₁ (C'.equation p) hkill y m₁ hm₁ hmy
  obtain ⟨hβp, hΛB⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.transcendenceFacts_apply M0 hDAF D hιbij hιbbij hftΛ C₁ L₁ A₁ σ₁ z₁ hker₁ hι₁ algΛ₁ hft₁ hcomp₁
    hzp₁ hpz₁ hFFz₁ hxα₁
  have hβF₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C₁.equation p) z₁ (C₁.equation p) = 0 := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
  have hxs : ∀ l ∈ C₁.xs, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C₁.equation p) z₁ (C₁.coord l) ≠ 0 := by
    intro l hl
    obtain ⟨i, rfl⟩ : l ∈ Set.range (C₁.xs.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hl
    obtain ⟨hm, hli⟩ := hrsp₁
    intro h0
    have h0' : algebraMap _ (Localization.AtPrime (z₁.map (Ideal.Quotient.mk (Ideal.span {C₁.equation p}))))
        (Ideal.Quotient.mk (Ideal.span {C₁.equation p}) (C₁.coord (C₁.xs.orderEmbOfFin rfl i))) = 0 := h0
    apply hli.ne_zero i
    rw [Ideal.toCotangent_eq_zero]
    show algebraMap _ (Localization.AtPrime (z₁.map (Ideal.Quotient.mk (Ideal.span {C₁.equation p}))))
      (Ideal.Quotient.mk (Ideal.span {C₁.equation p}) (C₁.coord (C₁.xs.orderEmbOfFin rfl i))) ∈ _
    rw [h0']; exact zero_mem _
  set X := ∏ l, C₁.coord l ^ δ l with hXdef
  have hXβ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C₁.equation p) z₁ X ≠ 0 := by
    rw [hXdef, map_prod]
    refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
    rw [map_pow]
    by_cases hl : l ∈ C₁.xs
    · exact pow_ne_zero _ (hxs l hl)
    · rw [hδ₁ l hl, pow_zero]; exact one_ne_zero
  have hnorm := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.iSup_untiltNorm_eq_tilt V hAC M0 red hred D hRC T Tb hMP C₁ L₁ δ A₁ σ₁ hsurj₁ hker₁ hι₁ (hspanT₁.trans hspanf₁)
  have hrat : ∀ f ∈ T, ∃ c m : S₁, m ∉ z₁ ∧ m * L₁.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltPreimage D f) - X * c ∈ Ideal.span {C₁.equation p} := fun f hf =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltNorm_ratio V hAC hF1 Λ M0 hNL C₁ algΛ₁ hft₁ z₁ hFFz₁ hΛB hDom hxα₁ hxs (L₁.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltPreimage D f)) X hXβ
      (fun j' τ' hl hd => by
        have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_biSup_of_mem T (fun f => (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C₁.equation p)) (j' (L₁.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltPreimage D f))) : ℝ)) hf
        rw [hnorm j' τ' hl hd] at h2
        exact_mod_cast h2)
  choose! c m hcm using hrat
  have hker₁' : RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C₁.equation p) z₁) = Ideal.span {C₁.equation p} := by
    ext y; rw [RingHom.mem_ker]; refine ⟨hDom y, fun hy => ?_⟩
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    rw [map_mul, hβF₁, mul_zero]
  have hq0 : (Ideal.span {C₁.equation p}).IsPrime := by rw [← hker₁']; exact RingHom.ker_isPrime _
  have hnot : ∀ y, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C₁.equation p) z₁ y ≠ 0 → y ∉ Ideal.span {C₁.equation p} := fun y hy h =>
    hy (by rw [← RingHom.mem_ker, hker₁']; exact h)
  have hTne : T.Nonempty := by obtain ⟨f, hf, -⟩ := hMP.2.2.1; exact ⟨f, hf⟩
  obtain ⟨fo, hfo, hcfo⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltNorm_unit_ratio V hAC hF1 C₁ z₁ hq0 hFFz₁ hpz₁ (hnot _ hβp) hxα₁
    (fun i hi => hnot _ (hxs i hi)) T (fun f => L₁.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltPreimage D f)) m c X (fun f hf => (hcm f hf).1)
    (fun f hf => (hcm f hf).2) (fun j' τ' hl hd => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltNorm_monomial_pos V C₁ j' τ' hl hd δ hδ₁)
    (fun j' τ' hl hd => by
      obtain ⟨f, hf, hfe⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.exists_eq_iSup T hTne
        (fun f => (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C₁.equation p)) (j' (L₁.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltPreimage D f))) : ℝ)) (fun _ => NNReal.coe_nonneg _)
      refine ⟨f, hf, ?_⟩
      have := hnorm j' τ' hl hd
      rw [← hfe] at this
      exact_mod_cast this)
  have hh₂ : c fo * ∏ f ∈ T, m f ∉ z₁ := by
    intro hc
    rcases hzp₁.mem_or_mem hc with hc | hc
    · exact hcfo hc
    · obtain ⟨f, hf, hmf⟩ := (hzp₁.prod_mem_iff).1 hc
      exact (hcm f hf).1 hmf
  obtain ⟨S₂, iR₂, iA₂, iL₂, C₂, L₂, Lb₂, A₂, σ₂, hrel₂, hΦ₂, -, -, hS₂⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.exists_localizationAway_descentData V D Tb Rb C₁ L₁ Lb₁ A₁ σ₁ z₁ δ f₀ (algebraMap S' S₁ Del) μ hS₁ _ hh₂
  have hU := IsLocalization.Away.algebraMap_isUnit (S := S₂) (c fo * ∏ f ∈ T, m f)
  rw [map_mul] at hU
  have hcU := isUnit_of_mul_isUnit_left hU
  have hmU : ∀ f ∈ T, IsUnit (algebraMap S₁ S₂ (m f)) := fun f hf => by
    classical
    have h2 := isUnit_of_mul_isUnit_right hU
    rw [← Finset.mul_prod_erase T m hf, map_mul] at h2
    exact isUnit_of_mul_isUnit_left h2
  exact ⟨S₂, iR₂, C₂, L₂, Lb₂, A₂, σ₂, _, δ, f₀, _, μ, hS₂,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.thirdDescentCondition_of_units D T hMP.1 C₁ L₁ C₂ L₂ δ hrel₂ hΦ₂ fo hfo c m (fun f hf => (hcm f hf).2) hmU hcU⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartLocalizationDescentOfNormality
