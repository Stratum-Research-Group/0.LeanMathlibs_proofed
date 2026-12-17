import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.TiltMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.ValuationComparison
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.RadiusOfCloseBalls
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.PowerSuprema
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.SupremaOnBalls
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.TeichmullerSuprema
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.GlobalIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.SmallRootExponent
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.Support
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.TiltIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.TransferToCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.BallPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.SupportBounds
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartIdeals
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall_eq_of_near {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp)
    {s : ℕ} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} (I : X.V.IdealSheafData) {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L : Fin s → Finset (Fin χ.n)}
    {γ : Fin χ.n → ℕ} (hχ : χ.IsStrictWithColours X L γ) {j j' : χ.S →+* WittVector p O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j)
    (hj' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j') (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j')
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall Vp χ γ j I = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall Vp χ γ j' I := by
  obtain ⟨hR, hball⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.radius_eq_of_close Vp hAC hχ hj hj' hc hd
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall
  rw [hR]
  congr 1
  ext r
  constructor
  · rintro ⟨j₁, h1, h2, h3, rfl⟩
    obtain ⟨h4, h5⟩ := (hball j₁ h1).2 ⟨h2, by exact_mod_cast h3⟩
    exact ⟨j₁, h1, h4, by exact_mod_cast h5, rfl⟩
  · rintro ⟨j₁, h1, h2, h3, rfl⟩
    obtain ⟨h4, h5⟩ := (hball j₁ h1).1 ⟨h2, by exact_mod_cast h3⟩
    exact ⟨j₁, h1, h4, by exact_mod_cast h5, rfl⟩

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_supOnBalls_chart_ideal (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.ExistsSupOnBallsChartIdeal.{u} p := by
  classical
  intro s X I M hM χ L γ hχ _hoi
  set xa : χ.S := ∏ i, χ.C.coord i ^ χ.C.α i with hxa
  set K := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (I.comap χ.c)).comap (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})) with hK
  obtain ⟨H, hH⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.exists_finset_span_eq (p := p) χ.S hχ.2.2.1 K
  have hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (X.π.comap χ.c) = Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) xa} := by
    apply SetLike.coe_injective
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdealOfSpec_eq]
    exact hχ.2.2.2.2.1
  have hsupp' : ((I.comap χ.c).support : Set (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})))) ⊆
      ((X.π.comap χ.c).support : Set (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})))) := by
    rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
    exact fun y hy => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.support_subset_of_pow_le hM hy
  obtain ⟨M', hM'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.exists_pow_mem_globalIdeal (I.comap χ.c) (X.π.comap χ.c) _ hsupp' hπ
  have hxaM : xa ^ M' ∈ Ideal.span (H : Set χ.S) := by
    rw [hH, hK, Ideal.mem_comap, map_pow]; exact hM'
  obtain ⟨q, T', hq, hT'mem, hkey⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.exists_power_sup_eq_finset_sup (p := p) χ.n χ.S χ.C γ hχ.2.2.2.2.2.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.exponent_eq_zero_of_not_mem hχ) H M'
  let tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S := Classical.choice (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.tilt_nonempty p X χ L γ hχ)
  have hval : ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp →
      ∀ (k : χ.S →+* WittVector p O) (τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ k → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C k (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp (tb.point τb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdealSheaf tb T') = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall Vp χ γ k I ^ q := by
    intro O _ _ _ Vp hAC k τb hk hc
    obtain ⟨jτ, hjT, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) χ.n χ.S χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.idealNormAt_tiltIdealSheaf, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall_eq_teichmuller Vp hAC X I hχ H (by rw [hH]) M' hxaM hk hc hjT, ← NNReal.coe_pow,
      hkey O Vp hAC (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) jτ hc.1 hjT]
  obtain ⟨d, hd, KC, hKCi, hKCs, hKCv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.transfer_tilt_ideal_to_chart p s X χ L γ hχ tb (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdealSheaf tb T') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.isIntegrallyClosed_tiltIdealSheaf tb T')
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.support_tiltIdealSheaf_subset X χ L γ hχ tb T' (M' * q) hT'mem) (by
      intro O _ _ _ Vp hac hsf τb τb' ht ht' hsb hdb
      obtain ⟨k, hk, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.exists_chartUntiltPoint_of_isTiltPoint Vp χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) ht
      obtain ⟨k', hk', hc'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.exists_chartUntiltPoint_of_isTiltPoint Vp χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') ht'
      have hr : 2 ≤ X.r0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.two_le_rootExponent s X χ L γ hχ O Vp k hk
      have hd' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist Vp χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') : ℝ) < Vp.v ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) (∏ l, χ.C.coord l ^ γ l)) := by
        rw [map_prod]
        simp only [map_pow]
        exact lt_of_le_of_lt hdb (by exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuation_lt_of_isStrict X χ L γ hχ hr Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) ht)
      obtain ⟨hsc, hdv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.ball_ascent Vp hac χ X.r0 hr γ hχ.2.2.2.1 k k' hk hk' _ _ hc hc' hsb hd'
      rw [hval O Vp hac k τb hk hc, hval O Vp hac k' τb' hk' hc',
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall_eq_of_near Vp hac I hχ hk hk' hsc (by exact_mod_cast hdv)])
  refine ⟨q * d, Nat.mul_pos hq hd, KC, hKCi, hKCs, ?_⟩
  intro O _ _ _ Vp hAC hSF k hk
  obtain ⟨τb, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.exists_corresponding_tilt_point Vp hAC χ k hk
  rw [hKCv O Vp hAC hSF k τb hk hc, hval O Vp hAC k τb hk hc, ← pow_mul]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartIdeals
