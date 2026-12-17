import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallStability
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionBound.StalkDimension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.ChartEquivalenceInvariants
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.IdealSupNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.MaximalNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.UniformizerPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.GlobalIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.SmallRootExponent
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.Support
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.BallPoints
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.NormalizationOverLocalizedIntegers
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.SecondCondition
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.isNoetherianRing_of_finiteType_localizedIntegers {S : Type u} [CommRing S] (h : ∃ f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* S, f.FiniteType) : IsNoetherianRing S := by
  obtain ⟨f, hf⟩ := h
  letI := f.toAlgebra
  haveI : Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) S := hf
  haveI : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
    IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
      (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)
  exact Algebra.FiniteType.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) S

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.chartModelRing_secondCondition_of (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerNormsConstantOnBalls.{u} p) (hTI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TiltIdealOnEveryStrictChart.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelPolynomial.{u} p := by
  intro s T Θ X J K W ν χ L γ tb Jb _ hCH hmeet R hA hRT
  obtain ⟨hFpr, hBJ, hAdm, hWin, -, hstr, -, -⟩ := hCH
  have hBK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallStable X K := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.window_ideal_ball_stable p hB hTI s T hFpr Θ X J K hBJ hAdm hWin
  have hdim : χ.n ≤ X.n := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionBound.chart_dimension_le_of_strict p s X χ L γ hstr ‹IsOpenImmersion χ.c› hmeet
  haveI hnoeth : IsNoetherianRing χ.S := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.isNoetherianRing_of_finiteType_localizedIntegers hstr.2.2.1
  obtain ⟨eW, eY, Kb, tf, tbf, heW, heY, -, hKbsupp, -, -, htf, htbf, hspanW, hspanY, hnorm⟩ := hRT
  have hφ : ∀ s, R.quotientBoundaryMap (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (R.ringEquiv s) := fun s => rfl
  have hφb : ∀ s, R.quotientPrimeMap (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (R.ringEquiv s) := fun s => rfl
  generalize R.quotientBoundaryMap = φ at hφ hspanW
  generalize R.quotientPrimeMap = φb at hφb hspanY
  obtain ⟨nχ, Sχ, Cχ, cχ, etχ⟩ := χ
  obtain ⟨Kf, Kbf, jj, F, Fb, red, D, Tf, Tbf, hn, σ, hτ, hα, hxs, hg, hFF⟩ := R
  dsimp only at hn σ hτ hα hxs hg hFF
  subst hn
  intro O _ _ _ Vp _ _ hac hsf
  dsimp only at hA hdim hφ hφb tf tbf htf htbf hspanW hspanY ⊢
  let χ0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p := ⟨D.n, Sχ, Cχ, cχ, etχ⟩
  obtain ⟨hι, hιb, -⟩ := hA
  have ht : ∀ i, σ (Cχ.coord i) = D.C.coord i := fun i => by
    have := congrArg (fun f => f (MvPolynomial.X i)) hτ
    simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord, MvPolynomial.rename_X] using this
  have hα' : ∀ i, D.C.α i = Cχ.α i := fun i => by simpa using hα i
  have hxs' : D.C.xs = Cχ.xs := by simpa using hxs
  refine ⟨⟨fun a => ?_, fun a => ?_, fun f g _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.localizedIntegers_ringHom_ext f g⟩, ?_⟩
  · exact RingHom.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.localizedIntegers_ringHom_ext ((algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) O).comp red)
      (WittVector.constantCoeff.comp (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)))) a
  · exact RingHom.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.localizedIntegers_ringHom_ext (D.algkb.comp red) ((Ideal.Quotient.mk _).comp D.algΛ)) a
  set xα : Sχ := ∏ i, Cχ.coord i ^ Cχ.α i with hxα
  have hσx : σ xα = ∏ i, D.C.coord i ^ D.C.α i := by
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.equiv_prod_coordinate_pow Cχ D.C σ.toRingHom ht Cχ.α).trans ?_
    simp only [hα']
  set mk := Ideal.Quotient.mk (Ideal.span {Cχ.equation p}) with hmk
  set mkp := Ideal.Quotient.mk (Ideal.span {((p : ℕ) : Sχ)}) with hmkp
  have hsp : Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (K.comap cχ)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (K.comap cχ) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdealOfSpec_eq, Ideal.span_eq]
  have hspb : Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (Kb.comap tb.e.inv)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (Kb.comap tb.e.inv) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdealOfSpec_eq, Ideal.span_eq]
  have hsuppK : ((K.comap cχ).support : Set (Spec (CommRingCat.of (Sχ ⧸ Ideal.span {Cχ.equation p})))) ⊆
      (X.π.comap cχ).support := by
    intro x hx
    rw [SetLike.mem_coe, Scheme.IdealSheafData.support_comap] at hx ⊢
    exact hWin.2.1 hx
  have hπspec : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (X.π.comap cχ) = Ideal.span {mk xα} := by
    apply SetLike.coe_injective
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdealOfSpec_eq]
    exact hstr.2.2.2.2.1
  obtain ⟨M, hM⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.exists_pow_mem_globalIdeal (K.comap cχ) (X.π.comap cχ) (mk xα) hsuppK hπspec
  have hxW : φ (mk xα) = D.ι D.πR := by
    rw [hφ, D.hπ]
    exact congrArg _ hσx
  have hπW := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.exists_uniformizer_pow_mem_span D.R D.ι hι φ Tf tf htf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (K.comap cχ)) eW (by rw [hspanW, hsp]) D.πR (mk xα)
    hxW M hM
  have hp0 : ((p : ℕ) : Kf) ≠ 0 := by
    intro h
    have h1 : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf 0 := by
      rw [map_natCast, map_zero]; exact h
    have h2 := FaithfulSMul.algebraMap_injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf h1
    haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.charZero_localizedIntegers.{u} p
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h2
  have hπR0 : ((D.πR : D.R) : Kf) ≠ 0 := by
    intro h0
    have hR0 : D.πR = 0 := Subtype.ext h0
    have h1 : D.ι D.πR = 0 := by rw [hR0, map_zero]
    rw [D.hπ] at h1
    have h2 : Ideal.Quotient.mk (Ideal.span {D.C.equation p}) ((p : ℕ) : D.S) = 0 := by
      have e : ((p : ℕ) : D.S) = D.C.equation p + (∏ i, D.C.coord i ^ D.C.α i) * D.C.g := by
        unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation; ring
      rw [e, map_add, map_mul]
      erw [h1]
      rw [zero_mul, add_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    have h3 : D.ι ((p : ℕ) : D.R) = D.ι 0 := by
      rw [map_natCast, map_zero, ← map_natCast (Ideal.Quotient.mk (Ideal.span {D.C.equation p}))]
      exact h2
    have h4 : ((p : ℕ) : D.R) = 0 := hι.1 h3
    exact hp0 (by simpa using congrArg (fun y : D.R => (y : Kf)) h4)
  have hxne : mkp xα ≠ 0 := by
    haveI := hstr.1
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.divisorMonomial_ne_zero_mod_prime Cχ
  have hsuppb : ∀ x ∈ (Kb.comap tb.e.inv).support, mkp xα ∈ x.asIdeal := by
    intro x hx
    rw [Scheme.IdealSheafData.support_comap] at hx
    have hx' : tb.e.inv.base x ∈ (Kb.support : Set tb.Vb.X) := hx
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 (hKbsupp hx')
    have hm' : tb.e.hom.base (tb.e.inv.base x) ∈ ⋃ l ∈ L m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p Cχ l := hm
    have hxx : tb.e.hom.base (tb.e.inv.base x) = x := by
      have := congrArg (fun f => f.base x) tb.e.inv_hom_id
      exact this
    rw [hxx] at hm'
    obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hm'
    obtain ⟨hlL, hlx⟩ := Set.mem_iUnion.1 hl
    have htl : mkp (Cχ.coord l) ∈ x.asIdeal := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_zeroLocus_spec_iff _ x).1 hlx
    have hlxs : l ∈ Cχ.xs := (hstr.2.2.2.2.2.2.2 m).1 hlL
    have hαl : 1 ≤ Cχ.α l := Cχ.α_pos l hlxs
    rw [hxα, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    refine Ideal.mul_mem_right _ _ ?_
    rw [map_pow]
    exact Ideal.pow_mem_of_mem _ htl _ hαl
  obtain ⟨Mb, hMb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.exists_pow_mem_of_mem_support (Kb.comap tb.e.inv) (mkp xα) hsuppb
  have hxY : φb (mkp xα) = D.ιb D.πRb := by
    rw [hφb, D.hπb]
    exact congrArg _ hσx
  have hπY := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.exists_uniformizer_pow_mem_span D.Rb D.ιb hιb φb Tbf tbf htbf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (Kb.comap tb.e.inv)) eY (by rw [hspanY, hspb]) D.πRb
    (mkp xα) hxY Mb hMb
  have hπRb0 : ((D.πRb : D.Rb) : Kbf) ≠ 0 := by
    intro h0
    have hR0 : D.πRb = 0 := Subtype.ext h0
    have h1 : φb (mkp xα) = φb 0 := by rw [hxY, hR0, map_zero, map_zero]
    exact hxne ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.quotientMap_bijective_of_equiv σ ((p : ℕ) : Sχ) ((p : ℕ) : D.S) (map_natCast σ p) φb hφb).1 h1)
  have hCh : ∀ (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (j : D.S →+* WittVector p O), D.IsChartLiftOf Vp P j →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ0 (j.comp σ.toRingHom) := by
    rintro P j ⟨-, -, ⟨τ₀, hL⟩, hDist, -, -⟩
    refine ⟨⟨τ₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.isLift_comp_equiv Cχ D.C σ.toRingHom ht hα' hxs' Vp j τ₀ hL⟩, ?_⟩
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (σ (Cχ.equation p)))
    rw [hFF]
    exact hDist
  have hUM : ∀ (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (j : D.S →+* WittVector p O), D.IsChartLiftOf Vp P j →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P Tf = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ0 (j.comp σ.toRingHom) K ^ eW := fun P j hj =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.maxUntiltNorm_eq Vp χ0 D σ hFF φ hφ K eW Tf tf htf hspanW P j hj
  have hTM : ∀ (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) Kbf) (τ : D.S →+* O), D.IsChartTiltOf Vp τP τ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tbf = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp (tb.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.quotientLiftOfCharP (τ.comp σ.toRingHom))) Kb ^ eY := fun τP τ hτ =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.maxTiltNorm_eq Vp χ0 D σ φb hφb tb Kb eY Tbf tbf htbf hspanY τP τ hτ
  have hγ1 : ∀ i ∈ D.C.xs, 1 ≤ γ i := by rw [hxs']; exact hstr.2.2.2.2.2.2.1
  have hαr : ∀ i, D.C.α i = X.r0 * γ i := fun i => by rw [hα']; exact hstr.2.2.2.1 i
  refine ⟨fun f hf => ?_, fun f hf => ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.exists_ne_zero_of_uniformizer_pow D.R Tf _ hπR0 hπW, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.exists_ne_zero_of_uniformizer_pow D.Rb Tbf _ hπRb0 hπY,
    hπW, hπY, ?_, X.r0, γ, Finset.univ, ?_, hαr, hγ1, ?_, ?_⟩
  · have h := (tf ⟨f, hf⟩).2
    rw [htf ⟨f, hf⟩] at h
    exact h
  · have h := (tbf ⟨f, hf⟩).2
    rw [htbf ⟨f, hf⟩] at h
    exact h
  · rintro P τP ⟨j, τ, hj, hτj, hc⟩
    rw [hUM P j hj, hTM τP τ hτj]
    refine hnorm O Vp hac hsf (j.comp σ.toRingHom) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.quotientLiftOfCharP (τ.comp σ.toRingHom)) (hCh P j hj) ?_
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.tiltPointChartHom_quotientLiftOfCharP]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.correspond_comp_equiv Cχ D.C σ.toRingHom ht hα' hFF Vp j τ hc
  · rw [Finset.card_univ, Fintype.card_fin]
    have := X.r0_ge
    omega
  · intro P Q j j' hj hj' hin
    rw [hUM Q j' hj', hUM P j hj]
    have hsc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp (j.comp σ.toRingHom) (j'.comp σ.toRingHom) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.sameCentre_comp_equiv σ.toRingHom Vp j j' hin.1
    have hd : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ0.C (j.comp σ.toRingHom) (j'.comp σ.toRingHom) : ℝ) <
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ((j.comp σ.toRingHom) (χ0.C.equation p)) ((j.comp σ.toRingHom) (∏ l, χ0.C.coord l ^ γ l)) := by
      show (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp Cχ (j.comp σ.toRingHom) (j'.comp σ.toRingHom) : ℝ) <
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (σ (Cχ.equation p))) (j (σ (∏ l, Cχ.coord l ^ γ l)))
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.wittDistance_comp_equiv Cχ D.C σ.toRingHom ht hxs' hFF Vp j j', hFF]
      have e2 : σ (∏ l, Cχ.coord l ^ γ l) = ∏ l, D.C.coord l ^ γ l := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.equiv_prod_coordinate_pow Cχ D.C σ.toRingHom ht γ
      rw [e2]
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.finsetSup_div_lt (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (D.C.equation p)) (j' (D.C.coord i) - j (D.C.coord i)))
        (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (D.C.equation p)) (j (D.C.logCoordOrOne i))) _ (fun h0 => ?_) (fun i => ?_)
      · haveI : IsEmpty (Fin D.n) := ⟨fun i => absurd i.2 (by omega)⟩
        obtain ⟨-, -, -, hDist, -, -⟩ := hj
        rw [Finset.univ_eq_empty, Finset.prod_empty, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.untiltNorm_isMultiplicativeNonarchimedean Vp hDist j).2.2.2.2.1]
        exact one_pos
      · have := hin.2 i
        simp only [Finset.mem_univ, ↓reduceIte] at this
        exact this
    have hball := hBK.2.2 O Vp hac hsf χ0 L γ hstr _ _ (hCh P j hj) (hCh Q j' hj') hsc hd
    rw [hball]
  · intro τP τQ τ τ' hτP hτQ hin
    rw [hTM τQ τ' hτQ, hTM τP τ hτP]
    obtain ⟨-, -, hT, -⟩ := hτP
    obtain ⟨-, -, hT', -⟩ := hτQ
    have ht1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.isTiltPoint_comp_equiv Cχ D.C σ.toRingHom ht hα' Vp τ hT
    have ht1' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.isTiltPoint_comp_equiv Cχ D.C σ.toRingHom ht hα' Vp τ' hT'
    obtain ⟨k, hk, hkc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.exists_chartUntiltPoint_of_isTiltPoint Vp χ0 (τ.comp σ.toRingHom) ht1
    obtain ⟨k', hk', hkc'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.exists_chartUntiltPoint_of_isTiltPoint Vp χ0 (τ'.comp σ.toRingHom) ht1'
    have hr : 2 ≤ X.r0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.two_le_rootExponent s X χ0 L γ hstr O Vp k hk
    have hsb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.sameCentreTilt_comp_equiv σ.toRingHom Vp τ τ' hin.1
    have hdb : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist Vp χ0.C (τ.comp σ.toRingHom) (τ'.comp σ.toRingHom) : ℝ) <
        Vp.v ((τ.comp σ.toRingHom) (∏ l, χ0.C.coord l ^ γ l)) := by
      show (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist Vp Cχ (τ.comp σ.toRingHom) (τ'.comp σ.toRingHom) : ℝ) < Vp.v (τ (σ (∏ l, Cχ.coord l ^ γ l)))
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.tiltDistance_comp_equiv Cχ D.C σ.toRingHom ht hxs' Vp τ τ']
      have e2 : σ (∏ l, Cχ.coord l ^ γ l) = ∏ l, D.C.coord l ^ γ l := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.equiv_prod_coordinate_pow Cχ D.C σ.toRingHom ht γ
      rw [e2]
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.finsetSup_div_lt (fun i => Vp.v (τ' (D.C.coord i) - τ (D.C.coord i))) (fun i => Vp.v (τ (D.C.logCoordOrOne i))) _
        (fun h0 => ?_) (fun i => ?_)
      · haveI : IsEmpty (Fin D.n) := ⟨fun i => absurd i.2 (by omega)⟩
        rw [Finset.univ_eq_empty, Finset.prod_empty, map_one, map_one]
        exact one_pos
      · have := hin.2 i
        simp only [Finset.mem_univ, ↓reduceIte] at this
        exact this
    obtain ⟨hsc, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.ball_ascent Vp hac χ0 X.r0 hr γ hstr.2.2.2.1 k k' hk hk' _ _ hkc hkc' hsb hdb
    have hball := hBK.2.2 O Vp hac hsf χ0 L γ hstr k k' hk hk' hsc hd
    have h1 := hnorm O Vp hac hsf k (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.quotientLiftOfCharP (τ.comp σ.toRingHom)) hk
      (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.tiltPointChartHom_quotientLiftOfCharP]; exact hkc)
    have h2 := hnorm O Vp hac hsf k' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.quotientLiftOfCharP (τ'.comp σ.toRingHom)) hk'
      (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.tiltPointChartHom_quotientLiftOfCharP]; exact hkc')
    rw [← h1, ← h2, hball]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.SecondCondition
