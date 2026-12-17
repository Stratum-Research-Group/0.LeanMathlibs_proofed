import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TeichmullerApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.GradedZariskiCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SupremumOnCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ChartLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BoundaryPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.DominationAndSpans
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltTubeBoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def TorusTwistLiftsOfGradedCharts : Prop := ∀ {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (n : ℕ)
  (S : Type u) [CommRing S], TorusTwistLiftOfGradedChart Vp n S

theorem supremumInvariantUnderTorusTwist_of_finiteNormalization (hFN : FiniteNormalization Λ) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsGradedStrictChartWithDimension Λ) (hTL : TorusTwistLiftsOfGradedCharts.{u} p)
    (hBR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) (hX : ChartPointExtendsAlongChartMap.{u}) : SupremumInvariantUnderTorusTwist Λ p κ red s t φ := by
  intro hB K _ _ _ O _ _ _ Vp j F eqv V T r₀ hVP hWin I _hI hII _hIc Ach _hAch _hAinv hAV
    P hP R hRA hcPR g hg
  obtain ⟨hFp, hsc, -, -, -, -, hAC⟩ := hVP
  have hPt : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB
  have hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN
  have hVar : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  have := (hC P.ξ P.dist).2.1
  have hWin' := hWin
  obtain ⟨⟨W, hWm, hVW⟩, hsnc, hVinv, -, -, hTm, hTpi, hr₀⟩ := hWin
  have hRV : R ∈ V := hAV hRA
  have hvar := hM.var hWm
  have hVv : IsNormalVariety V := hVar.openVar K V W hvar.1 hVW ⟨R, hRV⟩
  have sepV : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace V := hVv.2
  have hOv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver V F.X := fun R' hR' => hvar.2.2.1.1 R' (hVW.1 hR')
  have hXV : ∀ (Q : UntiltPoint Vp Λ K t) (R' : Subalgebra Λ K), R' ∈ V → IsCenter Q R' →
      untiltIdealNorm F.X F.π Q = untiltIdealNorm V (pullback F.X F.π) Q := by
    intro Q R' hR' hc
    have hov : Q.LiesOver (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC Q) := ⟨rfl, fun _ => rfl⟩
    rw [GaussPoint.untiltIdealNorm_eq_idealNorm hov, GaussPoint.untiltIdealNorm_eq_idealNorm hov]
    exact (hPt.norm_pull F.var hVv hOv F.idl ⟨R', hR', (GaussPoint.isCenter_iff_isCenteredAt hov).1 hc⟩).symm
  have hR1 : (1 : K) ∉ pullback F.X F.π R := BoundaryComponentGluing.one_notMem_pullback_of_untiltIdealNorm_lt_one hC hPt hM hWm hP.2 (hVW.1 hRV) hcPR
  obtain ⟨c, hRc, hcinv, 𝒢, hwt, hlift⟩ :=
    InvertibleBoundaryChart.exists_gradedZariskiChart_of_mem hB hFN hZ F hFp hsc hWin' hRV hR1
  have hAR : ∀ {B : Subalgebra Λ K} {R' : Subalgebra Λ K}, R' ∈ spec B → B ≤ R' := by
    intro B R' h; obtain ⟨q, -, rfl⟩ := h; exact le_localizationAt B q
  set xa : K := (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) with hxa
  have hxaA : xa ∈ c.A := (∏ i, c.xA i ^ c.C.α i : c.A).2
  have hxah : xa ∈ F.G.pc (∑ i, c.C.α i • 𝒢.wt i) := by
    have e : xa = ∏ i, ((c.xA i : c.A) : K) ^ c.C.α i := by
      rw [hxa]; push_cast; rfl
    rw [e]
    refine InvertibleBoundaryChart.prod_pow_mem_piece F.G Finset.univ _ c.C.α 𝒢.wt fun i _ hα => hwt i ?_
    by_contra hi; exact hα (c.C.α_zero i hi)
  have hpi : pullback F.X F.π R = spanIn R {xa} := c.pi R hRc
  have hxaR : xa ∈ R := hAR hRc hxaA
  have hvxa : P.seminorm xa = untiltIdealNorm V (pullback F.X F.π) P := (untiltIdealNorm_eq_seminorm_of_span_singleton hC sepV hRV hcPR hxaR hpi).symm
  have hlt : P.seminorm xa < 1 := by rw [hvxa, ← hXV P R hRV hcPR]; exact hP.2
  have hpos : 0 < P.seminorm xa := by
    have hov : P.LiesOver (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P) := ⟨rfl, fun _ => rfl⟩
    have hw := GaussPoint.mem_boundaryTube_of_mem_untiltTube hov hP.1
    have hs := BallSupremumNorm.iSup_toFun_pos_of_boundaryIdeal_subset_radicalIn hPt hM hVar hWm hVW hw.1 hRV ((GaussPoint.isCenter_iff_isCenteredAt hov).1 hcPR) (T' := {xa})
      (fun f hf => by rw [Finset.mem_singleton.1 hf]; exact hxaR)
      (fun f hf => by
        rw [hpi] at hf
        refine ⟨?_, 1, ?_⟩
        · have := MoveInvariantSeminorm.seminorm_le_of_mem_spanIn hC P hcPR (Set.singleton_subset_iff.2 hxaR) 1 zero_le_one
            (fun s hs => by rw [Set.mem_singleton_iff.1 hs]; exact (hcPR.2 xa hxaR).1) f hf
          exact this.1
        · rw [pow_one]; exact Submodule.subset_span (by simpa using hf))
    refine lt_of_not_ge fun h0 => ?_
    have : (⨆ f ∈ ({xa} : Finset K), (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P).v f) ≤ 0 :=
      Real.iSup_nonpos fun f => Real.iSup_nonpos fun hf => by
        rw [Finset.mem_singleton.1 hf]; exact h0
    linarith
  obtain ⟨jP, τP, hL⟩ := ChartLiftSupremum.exists_isChartLift_of_pos_of_lt_one hX hAC hC c P R hcPR hRc hpos hlt
  have hcP : c.A ≤ P.R := fun a ha => (hL.1 a ha).1
  choose c₀ hc₀g using fun k => exists_teichmuller_eq_of_norm_sub_one_lt_one hAC P.dist (g k) (hg k)
  have hc₀ : ∀ k, Vp.v ((c₀ k : O) - 1) < 1 := fun k => (hc₀g k).2
  have hgam : ∀ k, teichmullerUnitImage Vp P.ξ c₀ k = g k := fun k => Units.ext (hc₀g k).1
  set Pg := teichmullerTwist hC F.G c hcinv c₀ P hcP with hPg
  have hcPg : IsCenter Pg R := isCenter_teichmullerTwist hC F.G c hcinv c₀ hc₀ P hcP hRc hcPR
  obtain ⟨ST, hSTA, hSTh, hTgen⟩ := hTm.2.1 c.A c.chart hcinv c.sub
  obtain ⟨SI, hSIA, hSIh, hIgen⟩ := hII c.A c.chart hcinv c.sub
  have hrT : untiltIdealNorm V T P < 1 := by
    obtain ⟨m', hmM, hTmR⟩ := hTm.2.2 R hRV
    have hmR : m' ∈ R := hmM.1
    have e1 : untiltIdealNorm V T P = P.seminorm m' := untiltIdealNorm_eq_seminorm_of_span_singleton hC sepV hRV hcPR hmR hTmR
    have e2 : untiltIdealNorm V (pullback F.X F.π) P = P.seminorm (m' ^ r₀) :=
      untiltIdealNorm_eq_seminorm_of_span_singleton hC sepV hRV hcPR (R.pow_mem hmR r₀) (hTpi R hRV m' hTmR)
    rw [seminorm_pow hC P (hcPR.1 hmR)] at e2
    have h3 : P.seminorm m' ^ r₀ < 1 := by rw [← e2, ← hXV P R hRV hcPR]; exact hP.2
    rw [e1]
    refine lt_of_not_ge fun h4 => ?_
    exact absurd (one_le_pow₀ (n := r₀) h4) (not_le.2 h3)
  have hsup := ballSupNorm_teichmullerTwist hC hBR hAC F V sepV c (hTL Vp c.n c.S) hcinv 𝒢 hlift c₀ hc₀ ST SI hSTA hSTh hTgen hSIA hSIh
    hIgen hL hcP hrT
  have hPgR : Pg.R ∈ spec c.A :=
    ⟨_, instIsPrimeTwistKer F.G P (torusCharacter (teichmullerUnitImage Vp P.ξ c₀)) c.A hcinv hcP (unitCharacter_add _) (unitCharacter_zero _), rfl⟩
  have hxaPg : xa ∈ Pg.R := le_support_teichmullerTwist hC F.G c hcinv c₀ P hcP hxaA
  have hη' : (torusCharacter (teichmullerUnitImage Vp P.ξ c₀) (∑ i, c.C.α i • 𝒢.wt i) * P.η ⟨xa, hcP hxaA⟩ : UntiltField Vp P.ξ) ≠ 0 := by
    refine mul_ne_zero (fun h0 => ?_) (fun h0 => ?_)
    · have h5 := norm_unitCharacter_eq_one hC P.dist _ (liftedUnit_mem_oneUnits hC P.dist c₀ hc₀) (∑ i, c.C.α i • 𝒢.wt i)
      rw [h0, Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.untiltFieldNorm_zero hC P.dist] at h5
      exact zero_ne_one h5
    · have h5 : P.seminorm xa = 0 := by rw [seminorm_eq_norm_eval P (hcP hxaA), h0, Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.untiltFieldNorm_zero hC P.dist, NNReal.coe_zero]
      linarith
  have hη : Pg.η ⟨xa, hxaPg⟩ ≠ 0 := by
    rw [teichmullerTwist_eval_of_mem_piece hC F.G c hcinv c₀ P hcP hxah (hcP hxaA) hxaPg]; exact hη'
  have hU : IsUnitIn Pg.R xa := by
    by_contra hn
    exact hη ((Pg.ker ⟨xa, hxaPg⟩).2 hn)
  have h1 : (1 : K) ∈ pullback F.X F.π Pg.R := by
    rw [c.pi Pg.R hPgR]
    have hm := Submodule.smul_mem (Submodule.span Pg.R ({xa} : Set K)) (⟨xa⁻¹, hU.2.2⟩ : Pg.R)
      (Submodule.subset_span (Set.mem_singleton xa))
    have e : (⟨xa⁻¹, hU.2.2⟩ : Pg.R) • xa = 1 := by
      show xa⁻¹ * xa = 1
      exact inv_mul_cancel₀ hU.2.1
    rw [e] at hm
    exact hm
  have hXg := (hvar.2.2.2.2.2 Pg.R).mp ⟨hVW.1 (c.sub hPgR), h1⟩
  have hπg : untiltIdealNorm F.X F.π Pg = untiltIdealNorm F.X F.π P := by
    rw [hXV Pg R hRV hcPg, hXV P R hRV hcPR]
    exact untiltIdealNorm_eq_of_seminorm_eq_on_span hC sepV hRV hcPR hcPg (Set.singleton_subset_iff.2 hxaR) hpi (fun s hs => by
      rw [Set.mem_singleton_iff.1 hs]
      exact teichmullerTwist_seminorm_of_mem_piece hC F.G c hcinv c₀ hc₀ P hcP hxah (hcP hxaA) hxaPg)
  have hltg : untiltIdealNorm F.X F.π Pg < 1 := hπg ▸ hP.2
  refine ⟨Pg, ⟨⟨hXg.1, hXg.2, ⟨R, hRV, hcPg⟩, hltg⟩, hltg⟩, hcPg, hsup, ?_⟩
  intro L fl hRl hfl
  have hAR' : Ach ≤ R := hAR hRA
  have hflPg : ∀ l ∈ L, fl l ∈ Pg.R := fun l hl => hcPg.1 (hAR' (hfl l hl).1)
  have hsum : (∑ l ∈ L, fl l) ∈ Pg.R := sum_mem hflPg
  rw [seminorm_eq_norm_eval Pg hsum]
  have e : (⟨∑ l ∈ L, fl l, hsum⟩ : Pg.R) = ∑ l ∈ L.attach, (⟨fl l.1, hflPg l.1 l.2⟩ : Pg.R) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (Finset.sum_attach L fl).symm
  rw [e, map_sum]
  have e2 : ∀ l ∈ L.attach, Pg.η ⟨fl l.1, hflPg l.1 l.2⟩ =
      ((∏ k', g k' ^ l.1 k' : (UntiltField Vp P.ξ)ˣ) : UntiltField Vp P.ξ) * P.η ⟨fl l.1, hRl l.1 l.2⟩ := by
    intro l _
    rw [teichmullerTwist_eval_of_mem_piece hC F.G c hcinv c₀ P hcP (hfl l.1 l.2).2 (hRl l.1 l.2) (hflPg l.1 l.2)]
    unfold torusCharacter
    simp only [hgam]
    try rfl
  rw [Finset.sum_congr rfl e2]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization
