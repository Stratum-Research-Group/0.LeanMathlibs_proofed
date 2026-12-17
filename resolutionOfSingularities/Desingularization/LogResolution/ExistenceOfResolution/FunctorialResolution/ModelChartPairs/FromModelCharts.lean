import Desingularization.MathlibCompat.RingHom
import Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.GradedFractionOfBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.LevelZeroChart.LevelZeroCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ValuationsAgree
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.DeformationModelCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.ChartMapBirational
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.AwayRing
import Desingularization.LogResolution.ExistenceOfResolution.IntLocalizationAtPrime.BlowupHypotheses.BlowupHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.FromModelCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.deformationValuationsAgree_of_modelCharts (p : ℕ) [Fact p.Prime] (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.ExistsDeformationModelCharts.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.DeformationValuationsAgree.{u} p := by
  intro sB Bs s X ρ hO hMC hE χ L γ hL hχ χB LB γB hLB hχB B hf hZ S₁ _ G₀ g₀ hg _ T hT1 hT2 u _ hu W hWd hW1 hW2
  obtain ⟨K, K', _, _, _, _, _, _, _, F₀, X', V, O, _, _, _, Vp, _, hpF, hBOK, hAC, hF1, hS, A, σ, AB, σB,
    hAc, hAV, hσs, hσk, hπA, hABc, hABV, hσBs, hσBk, hπB, hΦ⟩ :=
    hM sB Bs s X ρ hO hMC hE χ L γ hL hχ χB LB γB hLB hχB B hf hZ
  have hTinj : ∀ s : χ.S, T s = 0 → Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) s = 0 := by
    obtain ⟨f, hf1, hf2⟩ := hf
    obtain ⟨-, hπ, ⟨U, hU, hiso⟩, -⟩ := hO
    haveI : IsDomain (χ.S ⧸ Ideal.span {χ.C.equation p}) := hL.2.1
    haveI : IsDomain (χB.S ⧸ Ideal.span {χB.C.equation p}) := hLB.2.1
    haveI := hχ
    haveI := hχB
    haveI := hiso
    obtain ⟨hinj, hfrac⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.chartMap_birational X Bs.X ρ hπ U hU χ χB hL.2.2.2.2.1 f hf2
    have hfmk : ∀ sB, f (Ideal.Quotient.mk _ sB) = Ideal.Quotient.mk _ (B.L.Φ sB) := fun sB =>
      RingHom.congr_fun hf1 sB
    intro s h0
    have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.restrictionAway_compatible G₀ g₀ hg f hfmk T hT1 hT2 hinj hfrac s 0 1 (by rw [h0, zero_mul, map_zero])
    rw [map_zero, map_one, one_mul] at hc
    exact hc.symm
  let c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) V :=
    { n := χ.n, S := χ.S, C := χ.C, A := A, chart := hAc, sub := hAV, σ := σ, surj := hσs, ker := hσk, pi := hπA }
  let cB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p F₀.π F₀.X :=
    { n := χB.n, S := χB.S, C := χB.C, A := AB, chart := hABc, sub := hABV, σ := σB, surj := hσBs, ker := hσBk,
      pi := hπB }
  have hkI : RingHom.ker σ ≤ u.comap (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})) := by
    rw [hσk, Ideal.span_le, Set.singleton_subset_iff]
    show Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (χ.C.equation p) ∈ u
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))]
    exact u.zero_mem
  have hq : (Ideal.map σ (u.comap (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})))).IsPrime :=
    Ideal.map_isPrime_of_surjective hσs hkI
  have hcq : Ideal.comap σ (Ideal.map σ (u.comap (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})))) =
      u.comap (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})) := by
    rw [Ideal.comap_map_of_surjective _ hσs]
    refine sup_eq_left.2 fun x hx => hkI ?_
    rw [RingHom.mem_ker]
    exact (Submodule.mem_bot _).1 (Ideal.mem_comap.1 hx)
  have hmemq : ∀ s, σ s ∈ Ideal.map σ (u.comap (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}))) ↔
      Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) s ∈ u := by
    intro s
    rw [← Ideal.mem_comap, hcq, Ideal.mem_comap]
  set q := Ideal.map σ (u.comap (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}))) with hqdef
  have hR' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A := ⟨q, hq, rfl⟩
  have hcorr : ∀ s, ((σ s : A) : K') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A q) ↔ Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) s ∈ u := by
    intro s
    rw [← hmemq]
    constructor
    · rintro ⟨-, hn⟩
      by_contra h
      exact hn ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hq (σ s)).2 h)
    · intro h
      exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR' (σ s).2, fun hU => ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hq (σ s)).1 hU) h⟩
  let D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.LevelZeroChart p F₀ X' V (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A q) :=
    { chart := c, baseChart := cB, baseLift := B, mem_spec := hR', chart_baseLift_eq := hΦ, chart_eq_value := fun a => a.elim0 }
  have hZ' : (1 : K') ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A q) := by
    rw [hπA _ hR']
    intro h1
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (SetLike.mem_coe.1 h1)
    rw [Subalgebra.smul_def, smul_eq_mul] at hr
    have hx0 : ((σ (∏ i, χ.C.coord i ^ χ.C.α i) : A) : K') ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hr
      exact zero_ne_one hr
    have hinv : ((σ (∏ i, χ.C.coord i ^ χ.C.α i) : A) : K')⁻¹ = (r : K') := (eq_inv_of_mul_eq_one_left hr).symm
    have hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A q) ((σ (∏ i, χ.C.coord i ^ χ.C.α i) : A) : K') :=
      ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR' (σ _).2, hx0, hinv ▸ r.2⟩
    exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hq _).1 hU) ((hmemq _).2 hu)
  haveI : IsFractionRing A K' := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isFractionRing_of_isFractionField hAc.2.1
  let σe : (χ.S ⧸ Ideal.span {χ.C.equation p}) ≃+* A :=
    (Ideal.quotEquivOfEq hσk.symm).trans (RingHom.quotientKerEquivOfSurjective hσs)
  have hσe : ∀ s, σe (Ideal.Quotient.mk _ s) = σ s := fun s => rfl
  let Tb : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+*
      FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) :=
    Ideal.Quotient.lift _ T (fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, hT1, mul_zero])
  let g := Tb.comp σe.symm.toRingHom
  have hgσ : ∀ s, g (σ s) = T s := by
    intro s
    show Tb (σe.symm (σ s)) = T s
    rw [← hσe, RingEquiv.symm_apply_apply]
    rfl
  have hginj : Function.Injective g := by
    rw [RingHom.injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨s, rfl⟩ := hσs a
    rw [hgσ] at ha
    have h1 := Ideal.Quotient.eq_zero_iff_mem.1 (hTinj s ha)
    rw [← hσk] at h1
    exact h1
  let T' : K' →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) :=
    IsFractionRing.lift hginj
  have hT'σ : ∀ s, T' ((σ s : A) : K') = T s := by
    intro s
    rw [← hgσ]
    exact IsFractionRing.lift_algebraMap hginj (σ s)
  have hψ' : ∀ sB, T' (algebraMap K K' ((D.baseChart.σ sB : D.baseChart.A) : K)) =
      algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
        (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ψ sB))) := by
    intro sB
    show T' (algebraMap K K' ((σB sB : AB) : K)) = _
    rw [← hΦ sB, hT'σ]
    exact hT2 sB
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.valuationsAgreeAtLevelZero (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.IntLocalizationAtPrime.BlowupHypotheses.normalizedBlowupIsVariety_intLocalizationAtPrime p) _
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IntegerLocalization.isLocalization_primeCompl p _) K K' p F₀ Bs.N X' V O Vp Bs.one_le_N hpF hBOK hAC hF1 hS
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.existsGradedFractionOfBaseIn _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A q) D hZ' S₁ G₀ g₀ hg T' hψ' (fun a => a.elim0) u (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A q) hR' hcorr W hWd hW1 hW2
  refine ⟨fun s => ?_, fun i hi => ?_⟩
  · rw [← hT'σ]
    exact key.1 _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR' (σ s).2)
  · rw [← hT'σ]
    exact key.2 i hi

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.FromModelCharts
