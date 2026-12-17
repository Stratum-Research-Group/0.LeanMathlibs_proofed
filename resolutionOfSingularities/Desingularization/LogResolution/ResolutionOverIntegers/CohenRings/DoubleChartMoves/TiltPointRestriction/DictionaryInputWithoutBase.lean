import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TiltPointRestriction.LogCoordsVanishing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TiltPointRestriction.CoordinateWeights
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.RelativeUnitsAndSpans
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.DictionaryInputTrivialMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebraUnramified
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebraReductionSurjective
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ZariskiChartsOfWindows
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem equivariantBoundaryVariety_ext {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {j : ℕ} {F F' : EquivariantBoundaryVariety Λ K j} (h1 : F.X = F'.X)
    (h2 : F.G = F'.G) (h3 : F.π = F'.π) (h4 : F.p = F'.p) : F = F' := by
  cases F
  cases F'
  cases h1
  cases h2
  cases h3
  cases h4
  rfl

theorem isStrictNormalCrossingsPrincipal_congr {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {π π' : IdealSheaf Λ K} {R : Subalgebra Λ K}
    (h : π' R = π R) (hs : IsStrictNormalCrossingsPrincipal π R) : IsStrictNormalCrossingsPrincipal π' R := by
  unfold IsStrictNormalCrossingsPrincipal IsSncAt at hs ⊢
  rw [h]
  exact hs

theorem trivialZeroSectionNbhdMap_exists_lift_map_eq {E B : Type u} [CommRing E] [CommRing B] (s : E →+* B) (b : Fin 0 → B) :
    ∃ ev : Localization.Away (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.trivialZeroSectionNbhdMap E).h →+* B, ev.comp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.trivialZeroSectionNbhdMap E).baseMap = s ∧ (∀ c, ev ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.trivialZeroSectionNbhdMap E).fiberCoord c) = b c) ∧
      s = ev.comp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.trivialZeroSectionNbhdMap E).tau :=
  ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.evalAwayOne s, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.trivialEval_comp_trivialLift s, fun c => c.elim0, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.trivialEval_comp_trivialLift s).symm⟩

theorem trivialZeroSectionNbhdMap_exists_lift_neg {E B : Type u} [CommRing E] [CommRing B] (s : E →+* B) (b : Fin 0 → B) :
    ∃ ev : Localization.Away (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.trivialZeroSectionNbhdMap E).h →+* B, ev.comp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.trivialZeroSectionNbhdMap E).baseMap = s ∧ ∀ c, ev ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.trivialZeroSectionNbhdMap E).fiberCoord c) = -b c :=
  ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.evalAwayOne s, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.trivialEval_comp_trivialLift s, fun c => c.elim0⟩

set_option maxHeartbeats 1000000 in
theorem dictionaryInputWithoutBaseOfGradedCharts_of_isNoetherianRing (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ]
    [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.DictionaryInputWithoutBaseOfGradedCharts Vp Λ kb := by
  intro hTilt hFO hQP hGr hRank hTD hCDOf hDim hCore hOvl hAdd hAJ hLiesOverIffCompatReduction hEx hUp hCen
  intro red mt t KV _ _ _ j F V Tv r₀ hRed hPr hWin hZ
  obtain ⟨e, s, φ, hB⟩ := hRed
  obtain ⟨hFp, hsc, hSemi, -, hBigR, -, hAlg⟩ := hPr
  obtain ⟨FV, hX, hG, hπ, hpF, TD, hTDP, -⟩ :=
    hTD hFO hQP red t s φ hB (hTilt red s t φ hB) F (fun _ => True) V Tv r₀ hFp hsc hWin hZ
  have ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t := ⟨hB.red_surj, hB.red_ker.trans hB.maxl⟩
  have hExistsWittBase : ExistsWittBase p red t := ⟨inferInstance, inferInstance, e, s, φ, hB⟩
  have hp : FV.p = p := hpF.trans hFp
  obtain ⟨R₀, hR₀, hR₀1⟩ := hZ.1
  obtain ⟨F', hX', hπ', hG', hMod⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.InvertibleBoundaryChart.exists_invertibleBoundaryVariety_of_windowHypotheses hB
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p kb Λ red e mt s t φ hB) F hFp hsc hWin ⟨R₀, hR₀⟩
  obtain rfl : FV = F'.toEquivariantBoundaryVariety := equivariantBoundaryVariety_ext (hX.trans hX'.symm) (hG.trans hG'.symm) (hπ.trans hπ'.symm)
    (hp.trans F'.pe.symm)
  have hpp : ∀ R ∈ V, pullback F'.X F'.π R = pullback F.X F.π R := fun R hR => by rw [hπ, hX, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.pullback_pullback_of_mem hR]
  have hstd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltStandingHypotheses Vp red F F'.toEquivariantBoundaryVariety V ek := ⟨hExistsWittBase, hsc, hBigR, hX, hG, hπ, hpF, hp, F'.algebraMap_mem_boundaryIdeal, hAlg, hSemi⟩
  obtain ⟨⟨W, hW, hVW⟩, hsnc, hinv, -, -, ⟨hTidl, -, hmono⟩, hr0, -⟩ := id hWin
  have hVV : IsOpenSubspace V V := ⟨subset_rfl, hVW.2⟩
  obtain ⟨m, CD, hgood, hcov, hxa⟩ := hCDOf red t F'.toEquivariantBoundaryVariety TD ek hp F'.algebraMap_mem_boundaryIdeal (fun zc R => LogCoordsVanishAt zc R) (by
    subst hX
    intro R hR h1
    obtain ⟨D, -⟩ := hGr red s t φ hB KV j F' F'.X F'.X R hMod hVV F'.inv hR
      (isStrictNormalCrossingsPrincipal_congr (hpp R hR) (hsnc R hR)) h1 ∅ (by simp)
    exact ⟨D.c, ⟨D.inv, D.𝒢, D.hwt, D.hσ⟩, D.mem, D.xsR⟩)
  have hTv : ∀ R ∈ V, ∃ g, Tv R = spanIn R {g} ∧ pullback F.X F.π R = spanIn R {g ^ r₀} := fun R hR => by
    obtain ⟨g, -, hg⟩ := hmono R hR
    exact ⟨g, hg, hr0 R hR g hg⟩
  have hm : 0 < m := by
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.card_tiltChart_pos_of_boundary CD (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.exists_one_not_mem_pullback_liftField TD (hX ▸ hR₀) ?_ (by rw [hpp R₀ hR₀]; exact hR₀1)) hxa
    obtain ⟨g, hgm, hg⟩ := hmono R₀ hR₀
    rw [hpp R₀ hR₀, hr0 R₀ hR₀ g hg]
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact mul_mem c.2 (pow_mem hgm.1 _)
  obtain ⟨C⟩ := hCore hOvl hAdd red t F (fun _ => True) V Tv r₀ F'.toEquivariantBoundaryVariety TD ek CD hExistsWittBase hX hG hπ hpF hFp F'.algebraMap_mem_boundaryIdeal hWin
    hcov hxa (fun a b => hDim red t F'.toEquivariantBoundaryVariety TD ek hExistsWittBase hp F'.algebraMap_mem_boundaryIdeal hRank (CD a) (CD b)) hm
  refine ⟨{
    FV := F'.toEquivariantBoundaryVariety, FV_X := hX, FV_G := hG, FV_π := hπ, FV_p := hpF, tiltData := TD, A := C.A, D := C.D,
    tor_eq := C.tor_eq, r₀_eq := C.r₀_eq, chain := C.chain, ib := C.ib, prod := C.prod, hp := hp, ek := ek,
    zc := fun i => (CD (C.e i)).zc, kap := fun i => (CD (C.e i)).kap, J := fun i => (CD (C.e i)).P.J,
    hJ := fun i => (CD (C.e i)).P.hJ, r' := fun i => (CD (C.e i)).P.numUnmatched, lab := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.labelEquiv C, nB := fun _ => 0,
    τ := fun i => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.trivialZeroSectionNbhdMap _, t0 := fun _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.mapsZero_trivialLift, add := fun _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.addOn_trivialLift,
    unr := fun i => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorAlgebraFormallyUnramified (p := p) kb _ _ _ _ _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.labelEquiv C i) (CD (C.e i)).P.hJ,
    ft := fun i => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.reducedChartAlgebraCondition (p := p) Λ kb red t ek KV _ _ _ (CD (C.e i)).kap _ _ (CD (C.e i)).zc.chart.1,
    sπ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.sectionModUniformizer C, tπ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.sectionModUniformizer C, sκ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.quotientSection_residueField C, tκ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.quotientSection_residueField C, Xmem := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.coord_mem_chartAlgebra C, sX := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.quotientSection_coord C, tX := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.quotientSection_coord C,
    σA := C.σA, σB := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.secondRadiusIndexEquiv C, θAmem := fun i => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.theta_mem_chartAlgebra_first C i, θBmem := fun i => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.theta_mem_chartAlgebra_second C i, sθ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.quotientSection_theta_eq_firstCoords C, tθ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.quotientSection_theta_eq_secondCoords C,
    bY := fun _ c => c.elim0, bix := fun _ => Function.Embedding.ofIsEmpty, b_ω := fun _ c => c.elim0,
    t_eq := fun i => trivialZeroSectionNbhdMap_exists_lift_map_eq (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.sectionModUniformizer C i) _, inv := fun i => trivialZeroSectionNbhdMap_exists_lift_neg (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.sectionModUniformizer C i) _, cen := hCen C.A C.D,
    RD := ?_, pointTransfer := ?_, exOver := ?_, model := hWin.1, TvPi := hTv, αJ' := ?_,
    coefA := fun i q hq => (mixedPresentationHasCoeffsInChart kb C.A.K (C.D.A i) (C.D.CA i) C.D.T q (C.D.chart i).1 (C.D.etale i).1
      (C.D.sep i).1 (C.D.T_mem i) hq).1,
    coefB := fun i q hq => (mixedPresentationHasCoeffsInChart kb C.A.K (C.D.A i) (C.D.CB i) C.D.T q (C.D.chart i).1 (C.D.etale i).2
      (C.D.sep i).2 (C.D.T_mem i) hq).1,
    coefT := fun i => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.hasCoeffsIn_expansion_of_isGradedSubalgebra C.A C.D i (C.prod.graded i).1,
    chartGerm := fun a => Fin.cast C.prod.j_eq.symm (Fin.natAdd j (Fin.cast C.prod.r_eq a)), Xw := ?_, θAw := ?_ }, hTDP⟩
  · intro i ζ P hval
    have hZ' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.mem_spec_and_uniformizer_lt_one_of_tubePoint (Vp := Vp) C.A C.D i ζ hval
    refine (hLiesOverIffCompatReduction red t F F'.toEquivariantBoundaryVariety V TD ek (CD (C.e i)) C.A.K (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.productExtension C i) hp hstd ζ.1 P.1 ⟨hZ'.1, hval, hZ'.2⟩ P.2).trans ?_
    constructor
    · rintro ⟨j', τ₀, ξ, ξe, ρ, h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨j', τ₀, ξ, ξe, ρ, h1, h2, h3, h4, fun a => ?_, h6, h7⟩
      rw [C.prod.X_eq a]
      exact h5 (Fin.cast C.prod.r_eq a)
    · rintro ⟨j', τ₀, ξ, ξe, ρ, h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨j', τ₀, ξ, ξe, ρ, h1, h2, h3, h4, fun b => ?_, h6, h7⟩
      have h := h5 (Fin.cast C.prod.r_eq.symm b)
      rw [C.prod.X_eq] at h
      exact h
  · intro i P j' τ₀ ξ ξe ρ β ρB hL hA hξe hR hβ hOm
    refine ⟨P, Relation.ReflTransGen.refl, j', τ₀, hL, hA, ?_⟩
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.trivialLift_tau_eq, hOm.1]
    exact hR
  · intro P
    obtain ⟨a, P', hR, hP'⟩ := hUp red t F F'.toEquivariantBoundaryVariety V TD ek m CD hstd hcov P.1 P.2
    rw [← C.e.apply_symm_apply a] at hP'
    obtain ⟨ζ, hZ', hL, -⟩ :=
      hEx red t F F'.toEquivariantBoundaryVariety V TD ek (CD (C.e (C.e.symm a))) C.A.K (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.productExtension C (C.e.symm a)) hstd P.1 P' P.2 hR hP'
    exact ⟨⟨ζ, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary.exists_tube_point_of_mem_spec C.A C.D (C.e.symm a) ζ hZ'.1 hZ'.2.1 hZ'.2.2⟩, hL⟩
  · intro i l hl P j' τ₀ hL hv
    rw [hAJ red t F'.toEquivariantBoundaryVariety TD ek (CD (C.e i)) hTDP l hl (hgood (C.e i) l ((CD (C.e i)).P.hJ hl))]
    congr 1
  · intro a
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hXw, -⟩ := TD.clauses
    refine ⟨fun b => torusWeight j TD.r (Fin.cast C.prod.r_eq a) (Fin.cast C.prod.j_eq b), ?_, ?_⟩
    · rw [C.prod.X_eq a]
      exact C.prod.G_eq _ _ (hXw _).2
    · intro a'
      simp only [torusWeight, Fin.val_cast, Fin.val_natAdd]
      by_cases h : a = a'
      · subst h
        simp
      · have h' : (a' : ℕ) ≠ (a : ℕ) := fun e => h (Fin.ext e.symm)
        simp [h, h']
  · intro i l
    obtain ⟨g, hg, hgw⟩ := CoordinateWeights.radiusCoord_exists_weight (CD (C.e i)) l
    refine ⟨fun b => g (Fin.cast C.prod.j_eq b), ?_, fun a' => hgw (Fin.cast C.prod.r_eq a')⟩
    rw [C.hθ i l]
    exact C.prod.G_eq _ _ hg

theorem existsDictionaryInputWithoutBase_iff_trivialMoves (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ExistsDictionaryInputWithoutBase Vp Λ kb ↔ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ExistsDictionaryInputTrivialMoves Vp Λ kb := Iff.rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase
