import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.FrobeniusPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingFromUntiltNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ColoredStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.SameUntiltPointBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.SupremaOnBalls
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.EtaleLifting
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ChartIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.UniquenessOfWindowIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdealExistence
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_supOnBallsIdeal (p : ℕ) [Fact p.Prime] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p) (hBT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartsBallTransport.{u} p)
    (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.ExistsSupOnBallsChartIdeal.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsSupOnBallsIdeal.{u} p := by
  classical
  have hPU := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.integralClosurePowOnChartExists (p := p)
  have hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.GlueIntegrallyClosedIdealsOnCharts.{u} p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.glue_integrally_closed_ideals_of_untilt_norm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.integrally_closed_ideal_eq_of_untilt_norm_eq_of_strict_charts (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.exists_strict_chart_of_strict_charts p hS))
  intro s X I M hM
  let Z : Set X.V := (X.π.support : Set X.V)
  have hch : ∀ z : Z, ∃ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ),
      χ.IsStrictWithColours X L γ ∧ IsOpenImmersion χ.c ∧ (z : X.V) ∈ Set.range χ.c.base := fun z => by
    obtain ⟨χ, L, γ, h1, h2, h3, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.exists_strict_chart_with_colors p hS s X ⊤ z trivial z.2
    exact ⟨χ, L, γ, h1, h2, h3⟩
  choose χ L γ hL hoi hzr using hch
  have hK0 := fun z : Z => hC s X I M hM (χ z) (L z) (γ z) (hL z) (hoi z)
  choose d hd KC hKCi hKCs hKCv using hK0
  have : QuasiCompact X.str := X.crs.2.2.1
  have : CompactSpace X.V := QuasiCompact.compactSpace_of_compactSpace X.str
  obtain ⟨t, ht⟩ := (X.π.support.isClosed.isCompact).elim_finite_subcover
    (fun z : Z => Set.range (χ z).c.base)
    (fun z => by have := hoi z; exact (χ z).c.isOpenEmbedding.isOpen_range)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzr ⟨z, hz⟩⟩)
  have hcov : ∀ z : Z, ∃ w ∈ t, (z : X.V) ∈ Set.range (χ w).c.base := fun z => by
    have := ht z.2
    simp only [Set.mem_iUnion] at this
    obtain ⟨w, hw, h⟩ := this
    exact ⟨w, hw, h⟩
  choose c hct hcr using hcov
  let D : ℕ := ∏ w ∈ t, d w
  have hDpos : 0 < D := Finset.prod_pos fun w _ => hd w
  have hK1 : ∀ z : Z, ∃ K : (Spec (CommRingCat.of ((χ (c z)).S ⧸ Ideal.span {(χ (c z)).C.equation p}))).IdealSheafData,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf K ∧
      (K.support : Set (Spec (CommRingCat.of ((χ (c z)).S ⧸ Ideal.span {(χ (c z)).C.equation p})))) ⊆
        ((X.π.comap (χ (c z)).c).support : Set (Spec (CommRingCat.of ((χ (c z)).S ⧸ Ideal.span {(χ (c z)).C.equation p})))) ∧
      ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
        ∀ j : (χ (c z)).S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp (χ (c z)) j →
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp (χ (c z)).asChartOfDomain j K = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall Vp (χ (c z)) (γ (c z)) j I ^ D := by
    intro z
    obtain ⟨K, h1, h2, h3⟩ := hPU s X (χ (c z)) (KC (c z)) (hKCi (c z)) (hKCs (c z))
      (∏ w ∈ t.erase (c z), d w) (Finset.prod_pos fun w _ => hd w)
    refine ⟨K, h1, h2, fun O _ _ _ Vp hac hsf j hj => ?_⟩
    rw [h3 O Vp hac hsf j hj, hKCv (c z) O Vp hac hsf j hj, ← pow_mul, Finset.mul_prod_erase t d (hct z)]
  choose K hKi hKs hKv using hK1
  have hstr : ∀ w : Z, (χ w).IsStrict X.π X.B := fun w =>
    ⟨(hL w).2.2.2.2.1, fun n => ⟨L w n, ((hL w).2.2.2.2.2.2.2 n).1, ((hL w).2.2.2.2.2.2.2 n).2⟩⟩
  obtain ⟨K', hK'i, hK's, hK'v⟩ := hG X.V X.str X.π X.B X.crs (fun z => χ (c z)) K
    (fun z => ⟨hstr (c z), hoi (c z), hcr z, hKi z, hKs z⟩)
    (fun O _ _ _ Vp hac hsf z₁ z₂ j₁ j₂ hj₁ hj₂ hSm => by
      rw [hKv z₁ O Vp hac hsf j₁ hj₁, hKv z₂ O Vp hac hsf j₂ hj₂,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall_eq_of_sameUntiltPoint hBT Vp hac hsf X I (hL (c z₁)) (hL (c z₂)) hj₁ hj₂ hSm])
  refine ⟨D, hDpos, K', hK'i, hK's, ?_⟩
  intro O _ _ _ Vp hAC hSF χ₁ L₁ γ₁ hχ₁ j hj
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ₁ j K' = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall Vp χ₁ γ₁ j I ^ D
  have hs₁ : χ₁.IsStrict X.π X.B :=
    ⟨hχ₁.2.2.2.2.1, fun n => ⟨L₁ n, (hχ₁.2.2.2.2.2.2.2 n).1, (hχ₁.2.2.2.2.2.2.2 n).2⟩⟩
  obtain ⟨x, hsp, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_center_mem_boundary Vp χ₁ X.π X.B hs₁ j hj
  let z : Z := ⟨_, hx⟩
  have := hoi (c z)
  obtain ⟨j₀, hCh₀, hSame⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.move_untilt_point Vp hAC hSF X.π X.B χ₁ hs₁ j hj x hsp (χ (c z)) (hcr z)
    (hL (c z)).2.2.2.2.1
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_norm_chart_independent p X.V K' O Vp (χ (c z)) χ₁ j₀ j hCh₀ hj hSame, hK'v O Vp hAC hSF z j₀ hCh₀,
    hKv z O Vp hAC hSF j₀ hCh₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall_eq_of_sameUntiltPoint hBT Vp hAC hSF X I (hL (c z)) hχ₁ hCh₀ hj hSame]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdealExistence
