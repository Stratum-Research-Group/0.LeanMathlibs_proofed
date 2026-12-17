import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.GradedLogLiftAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.GradedChartAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.OrbitNaturalData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedChartsCoverBoundary
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitAdaptedCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.AwayPullback Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions (VarsAreMonomial)

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem exists_gradedChartAtPoint_of_isStable (hB : FrobeniusLiftBase Λ p κ red s t φ)
    (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
    [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ}
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (hOK : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N)) (hStd : StandingHypotheses p F₀ X' V Vp N)
    (R : Subalgebra Λ K') (hRV : R ∈ V) (h1 : (1 : K') ∉ pullback X'.F.X X'.F.π R) (D₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAt p X'.F V R)
    (P : ∀ (n : ℕ) (A : Subalgebra Λ K'), (Fin n → A) → Finset (Fin n) → (Fin n → Fin l → ℤ) → Prop)
    (hS : IsStableUnderHomogeneousAway X'.F.G R P) (hP : P D₀.c.n D₀.c.A D₀.c.xA D₀.c.C.xs D₀.𝒢.wt) :
    ∃ E : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAtPoint p F₀ X' V R, P E.c.n E.c.A E.c.xA E.c.C.xs E.𝒢.wt := by
  classical
  haveI := hB.noeth
  obtain ⟨hsnc, hinv, -, W, hWm, hVW⟩ := id hStd
  have hRW : R ∈ W := hVW.1 hRV
  let F' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K' l p t :=
    { toEquivariantBoundaryVariety := X'.F, pe := X'.pEq.trans F₀.pe, algebraMap_mem_boundaryIdeal := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing Λ) F₀.algebraMap_mem_boundaryIdeal X',
      pinv := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.isPrincipalAt_boundaryIdeal_frameOverBase (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing Λ) F₀.pinv X' }
  have hvm : VarsAreMonomial F₀.toEquivariantBoundaryVariety X' V := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.varsAreMonomialOfModel Λ K K' F₀.toEquivariantBoundaryVariety X' V W hWm hVW.1
  obtain ⟨cB, hA, hπ, hxs⟩ := existsBaseChartAtPoint_of_existsStrictChart Λ p κ red s t φ (CompletedCoordinateChart.existsStrictChartWithDimension Λ) hB K K' F₀ N X' W R hOK hWm hRW h1
  obtain ⟨s₀, hs⟩ := cB.chart.1
  have hT : ∀ f ∈ s₀.image (algebraMap K K') ∪ Finset.univ.image X'.v, f ∈ R ∧ ∃ l', f ∈ X'.F.G.pc l' := by
    intro f hf
    rcases Finset.mem_union.1 hf with hf | hf
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
      refine ⟨hA g ?_, 0, X'.deg0 g⟩
      rw [← hs]; exact Algebra.subset_adjoin hg
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hf
      exact ⟨(hvm R hRV h1 a).1, _, X'.degv a⟩
  set T := s₀.image (algebraMap K K') ∪ Finset.univ.image X'.v with hTdef
  have hg : GradingProperties Λ := gradingProperties_of_chartAxioms (k := Λ) (chartAxioms_of_isNoetherianRing Λ)
  have hbot : X'.F.G.IsHomogeneous (⊥ : Subalgebra Λ K') := by
    intro x hx
    obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 hx
    refine Submodule.mem_iSup_of_mem 0 ⟨?_, ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ X'.F.G.one
    · exact Subalgebra.algebraMap_mem _ r
  have hBi := hg.adjoin (S := (T : Set K')) hbot (fun f hf => (hT f hf).2)
  have hBeq : Algebra.adjoin Λ (((⊥ : Subalgebra Λ K') : Set K') ∪ (T : Set K')) = Algebra.adjoin Λ (T : Set K') := by
    apply le_antisymm
    · exact Algebra.adjoin_le (Set.union_subset (fun x hx => (bot_le : (⊥ : Subalgebra Λ K') ≤ _) hx)
        Algebra.subset_adjoin)
    · exact Algebra.adjoin_mono Set.subset_union_right
  rw [hBeq] at hBi
  obtain ⟨f, hfA, ⟨d, hf⟩, hu, hBf⟩ := hg.spread D₀.inv hBi (Subalgebra.fg_adjoin_finset T) D₀.mem
    (Algebra.adjoin_le fun x hx => (hT x hx).1)
  have h0 : f ≠ 0 := hu.2.1
  obtain ⟨S', _, C', E', θ, 𝒢', h, hxs', hα, ht, -, -, -, hE, hwt, -, hσ', -⟩ :=
    GradedChartAway.exists_gradedChartAway_of_dvd_logCoords X'.F.G D₀.c D₀.𝒢 D₀.hσ ⟨f, hfA⟩ h0 hf ∅ (by simp) (by simpa using D₀.c.C.xs_ne)
  rw [Finset.sdiff_empty] at hxs'
  let D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAt p X'.F V R :=
    { c := GradedChartAway.adjoinInvZariskiChart D₀.c ⟨f, hfA⟩ h0 ∅ (by simp) C' E' hα (fun i => by rw [ht]; exact (hE _ _ (D₀.c.hx i).symm).symm)
      mem := by
        show R ∈ spec (adjoinInv D₀.c.A f)
        rw [(isNormalAffineChart_adjoinInv_and_spec_eq D₀.c.chart hfA h0).2]; exact ⟨D₀.mem, hu⟩
      inv := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousAwayCharts.isHomogeneous_adjoinInv X'.F.G D₀.inv hfA hf h0
      𝒢 := 𝒢'
      hwt := fun i hi => by rw [hwt]; exact D₀.hwt i (hxs' ▸ hi)
      hσ := hσ'
      xsR := fun i hi => D₀.xsR i (hxs' ▸ hi) }
  have hD : ∀ g ∈ T, g ∈ D.c.A := fun g hg' => hBf (Algebra.subset_adjoin hg')
  have hPOfD : P D.c.n D.c.A D.c.xA D.c.C.xs D.𝒢.wt := by
    show P D₀.c.n (adjoinInv D₀.c.A f) (fun i => GradedChartAway.toAdjoinInv D₀.c.A f (D₀.c.xA i)) C'.xs 𝒢'.wt
    rw [hxs', hwt]; exact hS _ _ _ _ _ ⟨f, hfA⟩ d D₀.c.chart D₀.inv hf hu hP
  have hAD : ∀ a ∈ cB.A, algebraMap K K' a ∈ D.c.A := by
    have hle : cB.A ≤ D.c.A.comap (IsScalarTower.toAlgHom Λ K K') := by
      rw [← hs, Algebra.adjoin_le_iff]
      intro g hg
      exact hD _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg))
    intro a ha
    exact hle ha
  obtain ⟨hmono, huniq⟩ := logCoordsAreSncAt Λ p κ red s t φ (FlatnessAndRegularity.kunzRegularity p) hB K' l F' V R D (hsnc R hRV) h1
  obtain ⟨L, hL⟩ := exists_gradedLogLiftAtPoint_of_isStableUnderHomogeneousAway F₀ X' V R D cB hAD hπ (fun i hi => hmono _ (hxs i hi)) (fun b => hmono _ (hvm R hRV h1 b)) huniq
    P hS hPOfD
  exact exists_gradedChartAtPoint_of_gradedLogLiftAtPoint (FlatnessAndRegularity.kunzRegularity p) F₀ X' V R L P hS hL

set_option maxHeartbeats 800000 in
theorem exists_naturalChartAtPoint_of_isHomogeneous (hB : FrobeniusLiftBase Λ p κ red s t φ)
    (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
    [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ}
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (hN : 1 ≤ N) (hOK : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N)) (hAC : MonicPolynomialsHaveRoots Vp)
    (hBoundedSeminormsArePullbacks : BoundedSeminormsArePullbacks Vp κ) (hStd : StandingHypotheses p F₀ X' V Vp N) (R : Subalgebra Λ K') (h1 : (1 : K') ∉ pullback X'.F.X X'.F.π R)
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAtPoint p F₀ X' V R) (hv : ∀ a, D.B.v a ∈ D.𝒢.𝒜 (Pi.single a 1)) :
    ∃ D' : NaturalChartAtPoint p F₀ N X' V R, D'.toGradedChartAtPoint = D.toGradedChartAtPoint := by
  haveI := hB.noeth
  obtain ⟨S₁, _, G₀, 𝒢₁, hι, hb, hψ, hF⟩ := existsGradedNaturalPolydiscAlgebra Λ p κ red s t φ hB K K' F₀ N X' V R D hN
  have hO := isDomain_quotient_naturalEquation G₀ hN D.domx (span_insert_coord_ne_top D)
  have hdom : IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) 1)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (by rw [map_one]; exact one_ne_zero))
  have hg : ZeroSection.zeroSectionModMonomial G₀ 1 = 1 := map_one _
  obtain ⟨T, hT1, hT2⟩ := existsLiftToFractionField Λ p κ red s t φ hB K K' F₀ N X' V R D.toGradedChartAtPoint hN S₁ G₀ 1 hg hdom
  have hV := liftMemValuationAndCoordinateValuationEqOfFaithful Λ p κ red s t φ (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety Λ hB (ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB))
  have hZR := zeroSectionRegularOfChartRegular_of_kunzRegularity.{u} fun p _ => FlatnessAndRegularity.kunzRegularity p
  have hC := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartRegularity.chartEquationNeZeroAndQuotientRegular_of_kunzRegularity Λ p κ red s t φ (FlatnessAndRegularity.kunzRegularity p)
  have hD := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.existsFractionWithBoundaryDenominator Λ p κ red s t φ
  have hZ := liftIsFractionAtZeroSectionOfFaithful_of_liftMemValuation Λ p κ red s t φ hV hZR hC hB K K' F₀ N X' V O Vp hN hOK hAC hBoundedSeminormsArePullbacks hStd hD R D.toGradedChartAtPoint h1 S₁ G₀ 1 hg
    hdom T hT1 hT2
  have hU := liftCoordinateIsUnitRatioOfFaithful_of_liftMemValuation Λ p κ red s t φ hV hZR hC hB K K' F₀ N X' V O Vp hN hOK hAC hBoundedSeminormsArePullbacks hStd hD R D.toGradedChartAtPoint h1 S₁ G₀ 1 hg
    T hT1 hT2
  have hne : ∀ i ∈ D.c.C.xs, toFractionRingAway G₀ 1 (G₀.ι₁ (D.c.C.coord i)) ≠ 0 := fun i hi h0 =>
    (hU i hi).1 (IsFractionRing.to_map_eq_zero_iff.1 h0)
  have hA : ∀ h ∈ D.c.A, ∀ (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) [u.IsPrime],
      ∃ w z : S₁, ZeroSection.zeroSectionModMonomial G₀ w ∉ u ∧ T h * toFractionRingAway G₀ 1 w = toFractionRingAway G₀ 1 z := fun h hh u _ => by
    obtain ⟨x, y, hy, hxy⟩ := hZ h hh u
    obtain ⟨w, z, h1, h2, -⟩ := exists_mul_toFractionRingAway_eq_of_mul_eq hg _ x y hxy
    exact ⟨w, z, h2 ▸ hy, h1⟩
  have hRU : ∀ i ∈ D.c.C.xs, ∀ (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) [u.IsPrime], ∃ w z : S₁,
      ZeroSection.zeroSectionModMonomial G₀ w ∉ u ∧ ZeroSection.zeroSectionModMonomial G₀ z = ZeroSection.zeroSectionModMonomial G₀ w ∧
        T ((D.c.xA i : D.c.A) : K') * (toFractionRingAway G₀ 1 (G₀.ι₁ (D.c.C.coord i)))⁻¹ * toFractionRingAway G₀ 1 w = toFractionRingAway G₀ 1 z := fun i hi u _ => by
    obtain ⟨x, y, hy, -, hxy, h⟩ := (hU i hi).2 u
    obtain ⟨w, z, h1, h2, h3⟩ := exists_mul_toFractionRingAway_eq_of_mul_eq hg (T ((D.c.xA i : D.c.A) : K') * (toFractionRingAway G₀ 1 (G₀.ι₁ (D.c.C.coord i)))⁻¹) x y (by
      rw [mul_right_comm, h, ← toFractionRingAway_apply, mul_right_comm, mul_inv_cancel₀ (hne i hi), one_mul])
    exact ⟨w, z, h2 ▸ hy, by rw [h2, h3, hxy], h1⟩
  have hPullbackRegularity : PullbackRegularity D G₀ T := PullbackRegularity.mk hT1 hT2 hA hne hRU
  obtain ⟨D', hD', -⟩ := exists_naturalChartAtPoint D G₀ 𝒢₁ T hN hPullbackRegularity hv hι hb hψ hF
  exact ⟨D', hD'⟩

theorem existsOrbitAdaptedNaturalChart : ExistsOrbitAdaptedNaturalChart Λ p κ red s t φ := by
  intro hB K K' _ _ _ _ _ _ _ _ F₀ N j X' V r hT _ _ _ O _ _ _ Vp hAC hBoundedSeminormsArePullbacks hStd R _ _ x D₀ hx hxR hO
  haveI := hB.noeth
  have hA : IsOrbitAdaptedCoordinates X'.F.G x R D₀.c.n D₀.c.A D₀.c.xA D₀.c.C.xs D₀.𝒢.wt := ⟨⟨D₀.mem, D₀.xsR⟩, hO⟩
  have hxs : ∀ i ∈ D₀.c.C.xs, ((D₀.c.xA i : D₀.c.A) : K') ∈ nonUnitsIn x := by
    obtain ⟨-, -, iν, Io, -, h2, h3, -⟩ := hO
    exact fun i hi => h3 i (h2 hi)
  obtain ⟨E, hE⟩ := exists_gradedChartAtPoint_of_isStable Λ p κ red s t φ hB K K' F₀ N X' V O Vp hT.1 hStd x hx.1 hx.2.1
    ⟨D₀.c, hA.2.1, D₀.inv, D₀.𝒢, D₀.hwt, D₀.hσ, hxs⟩ (IsOrbitAdaptedCoordinates X'.F.G x R) (isStableUnderHomogeneousAway_of_le X'.F.G hxR) hA
  obtain ⟨D, hv, hD⟩ := exists_gradedChartAtPoint_var_mem_homogeneous_single E (IsOrbitAdaptedCoordinates X'.F.G x R) hE
  obtain ⟨D', hD'⟩ := exists_naturalChartAtPoint_of_isHomogeneous Λ p κ red s t φ hB K K' F₀ N X' V O Vp hT.2 hT.1 hAC hBoundedSeminormsArePullbacks hStd x hx.2.1 D hv
  have h' : IsOrbitAdaptedCoordinates X'.F.G x R D'.c.n D'.c.A D'.c.xA D'.c.C.xs D'.𝒢.wt := by
    have : ∀ F : GradedChartAtPoint p F₀ X' V x, F = D.toGradedChartAtPoint → IsOrbitAdaptedCoordinates X'.F.G x R F.c.n F.c.A F.c.xA F.c.C.xs F.𝒢.wt := by
      rintro _ rfl; exact hD
    exact this _ hD'
  exact ⟨⟨⟨D'.c, D'.cB, D'.B, h'.1.1, D'.hΦ, D'.hv, D'.dom, D'.domx, D'.inv, D'.𝒢, D'.hwt, D'.hσ⟩, D'.S₁, D'.G, D'.𝒢₁,
    D'.hι₁, D'.hb0, D'.hψ0, D'.hFFn0, D'.hg0, D'.htS, D'.hu0⟩, h'.1.2, h'.2⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitAdaptedCoordinates
