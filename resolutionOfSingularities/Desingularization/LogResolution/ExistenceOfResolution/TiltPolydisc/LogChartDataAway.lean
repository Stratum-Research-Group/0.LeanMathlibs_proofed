import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.PrimeSubring
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.LogChartLocalizationAway
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.LogChartLocalizationAwaySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.RegularParametersLocalizationAway
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.RegularParametersLocalizationAwaySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverseChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverseSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartDataAway
section
open IsLocalRing
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.logChartData_localizationAway {p : ℕ} [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [CommRing kb] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes (p := p) Λ kb := by
  intro K Kb _ _ _ _ D T R S' _ C' L Lb A' σ' z δ f₀ hpack h hh
  obtain ⟨⟨hLL, hch, hRA, hsub, hsurj, hker, hι, ⟨alg', hft, halg⟩, hz, hpz, hFFz, htz, hiff, hf₀, hδ, hspan1,
    hspan2, hform, hprime, ⟨hAR, hloc, hregR, hrspR⟩, ⟨hzq, hregB, hrspB⟩⟩, hxα⟩ := hpack
  have hFFz' : Ideal.span {C'.equation p} ≤ z := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hFFz
  have hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R ((σ' h : A') : K) := by
    by_contra hnu
    obtain ⟨s, hs, e⟩ := (hiff (σ' h)).1 ⟨hAR (σ' h).2, hnu⟩
    have hmem : h - s ∈ RingHom.ker σ' := by rw [RingHom.mem_ker, map_sub, e, sub_self]
    rw [hker] at hmem
    have hadd := z.add_mem (hFFz' hmem) hs
    rw [sub_add_cancel] at hadd
    exact hh hadd
  have h0 : ((σ' h : A') : K) ≠ 0 := hu.2.1
  obtain ⟨hch2, hspec2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isNormalAffineChart_adjoinInv_and_spec_eq hch (σ' h).2 h0
  have hR2 : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A' ((σ' h : A') : K)) := by rw [hspec2]; exact ⟨hRA, hu⟩
  have hAR2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A' ((σ' h : A') : K) ≤ R := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_of_mem_spec hR2
  have hmono : ∀ {u : K}, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn A' u → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A' ((σ' h : A') : K)) u := fun hu' =>
    ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_adjoinInv _ _ hu'.1, hu'.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_adjoinInv _ _ hu'.2.2⟩
  have hfu : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A' ((σ' h : A') : K)) ((σ' h : A') : K) :=
    ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_adjoinInv _ _ (σ' h).2, h0, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.inv_mem_adjoinInv _ _⟩
  let al := algebraMap S' (Localization.Away h)
  let C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n (Localization.Away h) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mapLogChart C' al (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.formallyEtale_algebraMap_localizationAway h) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.essFiniteType_algebraMap_localizationAway h)
  have hFF'' : C''.equation p = al (C'.equation p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mapLogChart_equation C' al (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.formallyEtale_algebraMap_localizationAway h) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.essFiniteType_algebraMap_localizationAway h)
  let L'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C'' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mapLogChartHom L al rfl (fun i => rfl) rfl hFF''
  let Lb'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'') :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mapLogChartHom Lb al rfl (fun i => rfl) rfl (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.equation_chartTilt_eq_map C' C'' al)
  have hpal : al (p : S') = (p : Localization.Away h) := map_natCast al p
  refine ⟨Localization.Away h, inferInstance, inferInstance, inferInstance, C'', L'', Lb'',
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A' ((σ' h : A') : K), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.localizationAwayLift σ' h h0, rfl, rfl, fun i => rfl, rfl, rfl,
    fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.localizationAwayLift_algebraMap σ' h h0 s, ?_⟩
  refine ⟨⟨?_, hch2, hR2, fun R0 hR0 => hsub (by rw [hspec2] at hR0; exact hR0.1),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.localizationAwayLift_surjective σ' h h0 hsurj, ?_, ?_, ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.isPrime_map_localizationAway hz hh, ?_, ?_,
    fun i hi => Ideal.mem_map_of_mem _ (htz i hi), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mem_nonUnitsIn_iff_exists_mem_map_localizationAway σ' h h0 z hsurj hu hiff, hf₀,
    fun l hl => hδ l hl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show al.comp L.Φ = al.comp Lb.Φ
    rw [hLL]
  · rw [hFF'']; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.ker_localizationAwayLift σ' h h0 _ hker
  · intro s x hx
    show ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.localizationAwayLift σ' h h0 (al (L.Φ s)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A' _) : K) = x
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.localizationAwayLift_algebraMap]; exact hι s x hx
  · exact ⟨al.comp alg', RingHom.FiniteType.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.finiteType_algebraMap_localizationAway h) hft, by rw [← halg]; rfl⟩
  · rw [← hpal]; exact Ideal.mem_map_of_mem _ hpz
  · rw [hFF'']; exact Ideal.mem_map_of_mem _ hFFz
  · exact Set.ext fun x => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_spanIn_adjoinInv_iff (σ' h).2 h0, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_spanIn_adjoinInv_iff (σ' h).2 h0, hspan1]
  · have e : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.localizationAwayLift σ' h h0 (∏ l, C''.coord l ^ δ l) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A' _) : K) =
        ((σ' (∏ l, C'.coord l ^ δ l) : A') : K) := by
      have e2 : (∏ l, C''.coord l ^ δ l) = al (∏ l, C'.coord l ^ δ l) := by
        rw [map_prod]; simp only [map_pow]; rfl
      rw [e2]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.localizationAwayLift_algebraMap σ' h h0 _
    rw [e]
    exact Set.ext fun x => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_spanIn_adjoinInv_iff (σ' h).2 h0, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_spanIn_adjoinInv_iff (σ' h).2 h0, hspan2]
  · intro s''
    obtain ⟨s, k, es⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.exists_mul_algebraMap_pow_eq s''
    have hσ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.localizationAwayLift_mul_pow_eq σ' h h0 s'' s k es
    obtain ⟨m, u, a, a₁, hu1, ha, ha₁, hai, ha₁i, e1, e2⟩ := hform s
    obtain ⟨mh, uh, ah, a₁h, huh, hah, ha₁h, hahi, ha₁hi, e1h, e2h⟩ := hform (h ^ k)
    have hk : ((σ' (h ^ k) : A') : K) = ((σ' h : A') : K) ^ k := by
      rw [map_pow, SubmonoidClass.coe_pow]
    rw [hk] at e2h
    refine ⟨m + mh, u * uh * ((σ' h : A') : K) ^ k, a * a₁h, a₁ * ah,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_mul (hmono hu1) (hmono huh)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_pow hfu k), mul_mem ha ha₁h, mul_mem ha₁ hah,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.mul_mem_idealIntegralClosure_pow hai ha₁hi, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.mul_mem_idealIntegralClosure_pow ha₁i hahi, ?_, ?_⟩
    · rw [← e1, ← e2h]; ring
    · rw [← e2, ← e1h, ← hσ]; ring
  · intro i hi
    have e : Ideal.span {(p : Localization.Away h), C''.coord i} =
        (Ideal.span {(p : S'), C'.coord i}).map al := by
      rw [Ideal.map_span, Set.image_pair, hpal]; rfl
    rw [e]
    refine IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers h) _ _ (hprime i hi) ?_
    refine Set.disjoint_of_subset_right (Ideal.span_le.2 ?_) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.disjoint_powers_of_not_mem h z hz hh)
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    exact ⟨hpz, htz i hi⟩
  · refine ⟨hAR2, hloc, hregR, ?_⟩
    convert hrspR using 1
    all_goals first | rfl | exact heq_of_eq (funext fun i => Subtype.ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.localizationAwayLift_algebraMap σ' h h0 _))
  · have := hzq
    have hz2q := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.isPrime_map_quotient_map_localizationAway hpal hz hh hpz
    have := hz2q
    exact ⟨hz2q, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.isRegularLocalRing_localizationAway_quotient hpal hz hh hpz (fun i => C'.coord (C'.xs.orderEmbOfFin rfl i)) hregB hrspB⟩
  · have e : (∏ l, C''.coord l ^ C''.α l) = al (∏ l, C'.coord l ^ C'.α l) := by
      rw [map_prod]; simp only [map_pow]; rfl
    rw [e]; exact Ideal.mem_map_of_mem _ hxα

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartDataAway
