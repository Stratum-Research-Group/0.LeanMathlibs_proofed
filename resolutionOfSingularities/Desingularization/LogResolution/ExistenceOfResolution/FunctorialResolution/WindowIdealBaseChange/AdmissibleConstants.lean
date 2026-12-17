import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.SmoothPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.SmoothPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.SmoothIntegralClosure
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.SmoothLinkInvariants
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.TiltMaps
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.AdmissibleConstants
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isAdmissibleWindowConstants_comap (hCM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsCommonChartOverAtPoint.{u} p) (hCO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.ChartMapsPreserveUntiltPoints.{u} p) (hTE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.TiltsExistOnStrictCharts.{u} p)
    (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.GoodPointsComapSmooth.{u}) (hFI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.PrincipalizationInputComapSmooth.{u}) {s : ℕ} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s}
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (f : X'.V ⟶ X.V) (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X X' f)
    (J : X.V.IdealSheafData) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleWindowConstants T Θ X J) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleWindowConstants T Θ X' (J.comap f) := by
  obtain ⟨hD, hD', hz⟩ := hA
  refine ⟨hD, hD', fun z' hz' => ?_⟩
  have hπ : X'.π = X.π.comap f := hf.1.2.1
  have hfz : f.base z' ∈ (X.π.support : Set X.V) := by
    rw [hπ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.support_comap] at hz'
    exact hz'
  obtain ⟨χ, L, γ, hχ, hoi, ⟨w, hw⟩, tb, Jb, hJb, hsnc, hgood, hunion, hempty,
    ⟨Kb, e, he, hKbs, hKbN, hKbn⟩, KC, hKCi, hKCs, hKCn⟩ := hz (f.base z') hfz
  obtain ⟨χ', L', γ', w', hχ', hw', hoi', hover, -⟩ :=
    hCM s X X X' f f hf hf χ L γ hχ χ L γ hχ z' hz' w w hw hw
  obtain ⟨Φ, φq, φb, hq, hb, hc, -, hsm, hcol⟩ := hover
  obtain ⟨tb'⟩ := hTE s X' χ' L' γ' hχ'
  obtain ⟨hsmq, hpts⟩ := hCO s X X' f hf χ L γ hχ χ' L' γ' hχ' Φ φq φb hq hb hc hsm
  have hfb : Smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap tb tb' φb) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.smooth_tiltMap tb tb' φb hsm
  have hcolb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap_preimage_color χ.C χ'.C L L' tb tb' φb hcol
  have hLN := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackIntegralClosure.isLocallyNoetherian_variety p tb.Vb
  have hsupp : ∀ I : tb.Vb.X.IdealSheafData, (I.support : Set tb.Vb.X) ⊆ ⋃ m, tb.colour χ.C L m →
      ((I.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap tb tb' φb)).support : Set tb'.Vb.X) ⊆ ⋃ m, tb'.colour χ'.C L' m := by
    intro I hI y hy
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.support_comap] at hy
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hI hy)
    exact Set.mem_iUnion.mpr ⟨m, by rw [hcolb m]; exact hm⟩
  obtain ⟨g, hg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tower_comap_of_smooth hT (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap tb tb' φb) hfb hsnc (B' := tb'.colour χ'.C L')
    (I' := Jb.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap tb tb' φb)) hcolb rfl
  have hgs : Smooth (g Θ.m) := MorphismProperty.of_isPullback (hg Θ.m).1.flip hfb
  have hB : (T tb'.Vb (tb'.colour χ'.C L') (Jb.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap tb tb' φb))).B Θ.m =
      fun n => (g Θ.m) ⁻¹' (T tb.Vb (tb.colour χ.C L) Jb).B Θ.m n := funext (hg Θ.m).2.2
  have hch : ∀ {O : Type u} [CommRing O] (τb' : (χ'.S ⧸ Ideal.span {((p : ℕ) : χ'.S)}) →+* O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom (τb'.comp φb) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb').comp Φ.Φ := by
    intro O _ τb'
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom
    rw [RingHom.comp_assoc, hb, ← RingHom.comp_assoc]
  refine ⟨χ', L', γ', hχ', hoi' hoi hoi, ⟨w', hw'⟩, tb', Jb.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap tb tb' φb),
    ⟨?_, hsupp Jb hJb.2.1, ?_⟩, ?_, ?_, ?_, ?_, ⟨Kb.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap tb tb' φb), e, he, hsupp Kb hKbs, ?_, ?_⟩,
    ⟨KC.comap (Spec.map (CommRingCat.ofHom φq)), ?_, ?_, ?_⟩⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.integrallyClosed_comap_of_smooth _ Jb hJb.1
  · intro O _ _ _ Vp hAC hF j' τb' hj' hc'
    obtain ⟨hj, hc2, hN, -⟩ := hpts O Vp hAC hF j' τb' hj' hc'
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.idealNormAt_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tilt_point_comp_tiltMap, hJb.2.2 O Vp hAC hF _ _ hj hc2, hN J]
  · have hB' : tb'.colour χ'.C L' = fun n => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap tb tb' φb ⁻¹' tb.colour χ.C L n := funext hcolb
    refine ⟨?_, fun x => ?_, hsupp Jb hsnc.2.2⟩
    · rw [hB']
      exact hFI _ _ _ hfb _ _ hsnc.1
    · rw [hB']
      have := hG _ _ _ hfb _ ⊤ x (hsnc.2.1 _)
      rwa [Scheme.IdealSheafData.comap_top] at this
  · intro y
    rw [hB]
    have hc2 : (Jb.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap tb tb' φb)).comap
        ((T tb'.Vb (tb'.colour χ'.C L') (Jb.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap tb tb' φb))).p Θ.m) =
        (Jb.comap ((T tb.Vb (tb.colour χ.C L) Jb).p Θ.m)).comap (g Θ.m) := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, (hg Θ.m).1.w]
    rw [hc2]
    exact hG _ _ _ hgs _ _ y (hgood _)
  · rw [hB]
    ext y
    simp only [Set.mem_iUnion, Set.mem_preimage]
    have hw2 : ((T tb.Vb (tb.colour χ.C L) Jb).p Θ.m).base ((g Θ.m).base y) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap tb tb' φb).base
        (((T tb'.Vb (tb'.colour χ'.C L') (Jb.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap tb tb' φb))).p Θ.m).base y) := by
      rw [← Scheme.Hom.comp_apply, (hg Θ.m).1.w, Scheme.Hom.comp_apply]
    have hu := Set.ext_iff.mp hunion ((g Θ.m).base y)
    simp only [Set.mem_iUnion, Set.mem_preimage] at hu
    rw [hu, hw2]
    simp only [hcolb, Set.mem_preimage]
  · intro m hm
    rw [(hg Θ.m).2.2 m, hempty m hm, Set.preimage_empty]
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isNormalizedBlowup_of_isPullback hKbN (hg Θ.m).1
  · intro O _ _ _ Vp hAC hF τb' htp
    have htp2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom (τb'.comp φb)) := by
      rw [hch]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isTiltPoint_comp_logLift Vp Φ _ htp
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.idealNormAt_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tilt_point_comp_tiltMap, hKbn O Vp hAC hF _ htp2,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tower_gauge_comap hT Θ Vp _ hfb hsnc hcolb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tilt_point_comp_tiltMap]
  · have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isLocallyNoetherian_chartDomain X χ L γ hχ
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.integrallyClosed_comap_of_smooth _ KC hKCi
  · intro y hy
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.support_comap] at hy
    have h1 := hKCs hy
    rw [hπ, ← Scheme.IdealSheafData.comap_comp, hc, Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.support_comap]
    exact h1
  · intro O _ _ _ Vp hAC hF j' τb' hj' hc'
    obtain ⟨hj, hc2, -, hKN⟩ := hpts O Vp hAC hF j' τb' hj' hc'
    rw [hKN KC, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tower_gauge_comap hT Θ Vp _ hfb hsnc hcolb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tilt_point_comp_tiltMap]
    exact hKCn O Vp hAC hF _ _ hj hc2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.AdmissibleConstants
