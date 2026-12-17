import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.AwayLiftKernel
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.FiniteTypeAway
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.IntegralClosurePowers
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.LiftToField
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.RegularityAway
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.ChartDataAway
section
open IsLocalRing
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.regular_localizationAway_of_eq {S' : Type u} [CommRing S'] (h F : S') (F'' : Localization.Away h)
    (hF : F'' = algebraMap S' _ F) (z : Ideal S') (hFz : F ∈ z) (hh : h ∉ z)
    {s : ℕ} (x : Fin s → S') (x'' : Fin s → Localization.Away h) (hx : ∀ i, x'' i = algebraMap S' _ (x i))
    (hz' : (z.map (Ideal.Quotient.mk (Ideal.span {F}))).IsPrime)
    (hreg : letI := hz'; IsRegularLocalRing (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {F})))))
    (hxp : letI := hz'; _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i => algebraMap _ (Localization.AtPrime (z.map (Ideal.Quotient.mk
      (Ideal.span {F})))) (Ideal.Quotient.mk (Ideal.span {F}) (x i)))) :
    ∃ (hz'' : ((z.map (algebraMap S' (Localization.Away h))).map (Ideal.Quotient.mk (Ideal.span {F''}))).IsPrime),
      letI := hz''
      IsRegularLocalRing (Localization.AtPrime ((z.map (algebraMap S' (Localization.Away h))).map
        (Ideal.Quotient.mk (Ideal.span {F''})))) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i => algebraMap _ (Localization.AtPrime ((z.map (algebraMap S' (Localization.Away h))).map
        (Ideal.Quotient.mk (Ideal.span {F''})))) (Ideal.Quotient.mk (Ideal.span {F''}) (x'' i))) := by
  subst hF
  obtain rfl : x'' = fun i => algebraMap S' _ (x i) := funext hx
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.regular_localizationAway h F z hFz hh x hz' hreg hxp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.isPartOfRegularSystemOfParameters_congr {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] {R : Subalgebra kb Kb}
    [IsLocalRing R] {s : ℕ} (v w : Fin s → Kb) (hv : ∀ i, v i ∈ R) (hw : ∀ i, w i ∈ R) (e : ∀ i, v i = w i)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i => (⟨w i, hw i⟩ : R))) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i => (⟨v i, hv i⟩ : R)) := by
  obtain rfl : v = w := funext e
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartData_localizationAway {p : ℕ} [Fact p.Prime] {Λ kb : Type u} [CommRing Λ] [Field kb] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes (p := p) Λ kb := by
  intro K Kb _ _ _ _ D Tb Rb S' _ C' L Lb A' σ' z δ f₀ hP h hh
  obtain ⟨⟨hΦ, hA'c, hRbA', hspecA', hsurj, hker, hι, ⟨algΛ', hft, hcomp⟩, hzP, hpz, hFFz, htz, hN, hf₀,
    hδ, hspanT, hspanf, hbir, hprime, ⟨hAR, hlocRb, hregRb, hpartRb⟩, ⟨hz', hreg', hpart'⟩⟩, hxα⟩ := hP
  haveI : FaithfulSMul kb Kb := (faithfulSMul_iff_algebraMap_injective kb Kb).2 (algebraMap kb Kb).injective
  have hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing kb
  have hpz' : Ideal.span {(p : S')} ≤ z := Ideal.span_le.2 (Set.singleton_subset_iff.2 hpz)
  have hkerz : ∀ s, ((σ' s : A') : Kb) = 0 → s ∈ z := fun s hs =>
    hpz' (hker ▸ (RingHom.mem_ker.2 (Subtype.ext hs)))
  have hh0 : ((σ' h : A') : Kb) ≠ 0 := fun h0 => hh (hkerz h h0)
  have hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb ((σ' h : A') : Kb) := by
    by_contra hn
    obtain ⟨s, hs, he⟩ := (hN (σ' h)).1 ⟨hAR (σ' h).2, hn⟩
    have : h - s ∈ z := hkerz _ (by rw [map_sub, he, sub_self]; rfl)
    exact hh (by simpa using z.add_mem this hs)
  obtain ⟨hA''c, hspec''⟩ := hB.away_chart hA'c (σ' h).2 hh0
  have hcompat : ∀ s' : S', ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift hB A' σ' h hh0 (algebraMap S' (Localization.Away h) s') :
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A' ((σ' h : A') : Kb)) : Kb) = ((σ' s' : A') : Kb) := fun s' => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField_algebraMap A' σ' h hh0 s'
  have hd : Disjoint ((Submonoid.powers h : Submonoid S') : Set S') ↑z := by
    rw [Set.disjoint_left]
    rintro _ ⟨e, rfl⟩ hm
    exact hh (hzP.mem_of_pow_mem e hm)
  refine ⟨Localization.Away h, inferInstance, inferInstance, inferInstance, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartAway C' h,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartHomMap L (algebraMap S' _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartAway C' h) rfl (fun _ => rfl) rfl (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartAway_equation C' h),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartHomMap Lb (algebraMap S' _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartAway C' h)) rfl (fun _ => rfl) rfl (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.tilt_equation_eq_map C' _ _),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A' ((σ' h : A') : Kb), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift hB A' σ' h hh0, rfl, rfl, fun _ => rfl, rfl, rfl, hcompat, ?_⟩
  refine ⟨⟨?_, hA''c, ?_, ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift_surjective hB A' σ' hsurj h hh0, ?_, ?_, ⟨(algebraMap S' _).comp algΛ', ?_, ?_⟩,
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers h) _ z hzP hd, ?_, ?_,
    fun i hi => Ideal.mem_map_of_mem _ (htz i hi), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.mem_nonUnitsIn_iff_awayLift hB Rb A' σ' hsurj h hh0 z hAR hu hN, hf₀, hδ,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.spanIn_eq_of_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.le_away _ _) hspanT, ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.exists_form_awayLift hB D.Rb A' Tb σ' h hh0 f₀ hbir, ?_, ?_, ?_⟩, ?_⟩
  · show (algebraMap S' _).comp L.Φ = (algebraMap S' _).comp Lb.Φ
    rw [hΦ]
  · rw [hspec'']; exact ⟨hRbA', hu⟩
  · rw [hspec'']; exact fun R hR => hspecA' hR.1
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift_ker hB A' σ' h hh0 _ hker, map_natCast]
  · intro s x hx
    show ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift hB A' σ' h hh0 (algebraMap S' _ (L.Φ s)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A' ((σ' h : A') : Kb)) : Kb) = x
    rw [hcompat]; exact hι s x hx
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.algebraMap_localizationAway_finiteType h).comp hft
  · show ((algebraMap S' _).comp L.Φ).comp D.algΛ = (algebraMap S' _).comp algΛ'
    rw [RingHom.comp_assoc, hcomp]
  · rw [← map_natCast (algebraMap S' (Localization.Away h))]; exact Ideal.mem_map_of_mem _ hpz
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartAway_equation]; exact Ideal.mem_map_of_mem _ hFFz
  · have e : (∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartAway C' h).coord l ^ δ l) = algebraMap S' _ (∏ l, C'.coord l ^ δ l) := by
      simp only [map_prod, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartAway_coord]
    rw [e, hcompat]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.spanIn_eq_of_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.le_away _ _) hspanf
  · intro i hi
    have e : Ideal.span {((p : ℕ) : Localization.Away h), (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartAway C' h).coord i} =
        (Ideal.span {(p : S'), C'.coord i}).map (algebraMap S' _) := by
      rw [Ideal.map_span, Set.image_pair, map_natCast]; rfl
    rw [e]
    refine IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers h) _ _ (hprime i hi) ?_
    rw [Set.disjoint_left]
    rintro _ ⟨e, rfl⟩ hm
    have hle : Ideal.span {(p : S'), C'.coord i} ≤ z :=
      Ideal.span_le.2 (Set.insert_subset hpz (Set.singleton_subset_iff.2 (htz i hi)))
    exact hh (hzP.mem_of_pow_mem e (hle hm))
  · refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.away_le_of_isUnitIn hB (σ' h).2 hh0 hAR hu, hlocRb, hregRb, ?_⟩
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.isPartOfRegularSystemOfParameters_congr _ _ _ _ (fun i => ?_) hpartRb
    exact hcompat _
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.regular_localizationAway_of_eq h (C'.equation p) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartAway_equation C' h) z hFFz hh _ _ (fun _ => rfl) hz' hreg' hpart'
  · have e : (∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartAway C' h).coord l ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartAway C' h).α l) = algebraMap S' _ (∏ l, C'.coord l ^ C'.α l) := by
      simp only [map_prod, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartAway_coord]; rfl
    rw [e]; exact Ideal.mem_map_of_mem _ hxα

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.ChartDataAway
