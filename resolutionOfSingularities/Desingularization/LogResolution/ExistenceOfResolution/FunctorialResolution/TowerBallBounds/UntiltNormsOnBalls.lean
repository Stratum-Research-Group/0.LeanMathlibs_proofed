import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.MonomialNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ReductionToImagePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.PullbackOverCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsBallStability
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.ChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.StrictImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.SupportBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.TowerNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.UntiltNormsOnBalls
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.ballNormValues (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (γ : Fin χ.n → ℕ) (j : χ.S →+* WittVector p O)
    (I : V.IdealSheafData) : Set ℝ :=
  {r : ℝ | ∃ j'' : χ.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j'' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j'' ∧
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j'' : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)) ∧ r = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j'' I}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltIdealNorm_le_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (I : V.IdealSheafData) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j I ≤ 1 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
  exact Real.sSup_le (by rintro r ⟨s, -, rfl⟩; exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_le_one _ _ _) zero_le_one

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.bddAbove_ballNormValues (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (γ : Fin χ.n → ℕ)
    (j : χ.S →+* WittVector p O) (I : V.IdealSheafData) : BddAbove (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.ballNormValues Vp χ γ j I) :=
  ⟨1, by rintro r ⟨j'', -, -, -, rfl⟩; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltIdealNorm_le_one Vp χ j'' I⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltIdealNorm_mem_ballNormValues (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (γ : Fin χ.n → ℕ)
    (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (I : V.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j I ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.ballNormValues Vp χ γ j I :=
  ⟨j, hj, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.sameCentre_refl Vp j, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.untiltDistance_self, NNReal.coe_zero]; exact NNReal.coe_nonneg _, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltIdealNorm_le_sSup_ballNormValues (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (γ : Fin χ.n → ℕ)
    (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (I : V.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j I ≤ sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.ballNormValues Vp χ γ j I) :=
  le_csSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.bddAbove_ballNormValues Vp χ γ j I) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltIdealNorm_mem_ballNormValues Vp χ γ j hj I)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.sSup_ballNormValues_nonneg (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (γ : Fin χ.n → ℕ)
    (j : χ.S →+* WittVector p O) (I : V.IdealSheafData) : 0 ≤ sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.ballNormValues Vp χ γ j I) :=
  Real.sSup_nonneg (by rintro r ⟨j'', -, -, -, rfl⟩; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.untiltIdealNorm_nonneg Vp χ j'' I)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.isStrict_of_isStrictWithColours {s : ℕ} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L : Fin s → Finset (Fin χ.n)}
    {γ : Fin χ.n → ℕ} (h : χ.IsStrictWithColours X L γ) : χ.IsStrict X.π X.B :=
  ⟨h.2.2.2.2.1, fun n => ⟨L n, (h.2.2.2.2.2.2.2 n).1, (h.2.2.2.2.2.2.2 n).2⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltNorm_radius_pow_rootOrder (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {s : ℕ} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L : Fin s → Finset (Fin χ.n)}
    {γ : Fin χ.n → ℕ} (h : χ.IsStrictWithColours X L γ) (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)) : ℝ) ^ X.r0 =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ i, χ.C.coord i ^ χ.C.α i)) := by
  have e : (∏ i, χ.C.coord i ^ χ.C.α i) = (∏ l, χ.C.coord l ^ γ l) ^ X.r0 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h.2.2.2.1 i, ← pow_mul, mul_comm]
  rw [e, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_pow Vp hj.2]
  push_cast; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltIdealNorm_boundary (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {s : ℕ} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L : Fin s → Finset (Fin χ.n)}
    {γ : Fin χ.n → ℕ} (h : χ.IsStrictWithColours X L γ) (j : χ.S →+* WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j X.π = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ i, χ.C.coord i ^ χ.C.α i)) : ℝ) :=
  le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_le_of_span Vp χ j X.π _ h.2.2.2.2.1)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_le_untiltIdealNorm Vp χ j X.π (by rw [h.2.2.2.2.1]; exact Ideal.subset_span rfl))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltNorm_radius_lt_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {s : ℕ} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L : Fin s → Finset (Fin χ.n)}
    {γ : Fin χ.n → ℕ} (h : χ.IsStrictWithColours X L γ) (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)) : ℝ) < 1 := by
  have h1 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.untiltIdealNorm_boundary_mem_Ioo Vp χ j X.π X.B (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.isStrict_of_isStrictWithColours h) hj).2
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltIdealNorm_boundary Vp h j, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltNorm_radius_pow_rootOrder Vp h j hj] at h1
  have hr : X.r0 ≠ 0 := by have := X.r0_ge; omega
  exact (pow_lt_one_iff_of_nonneg (NNReal.coe_nonneg _) hr).mp h1

end

section

variable {p : ℕ} [Fact p.Prime]

section
variable (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) (I : X0.V.IdealSheafData) (L : ℕ)
  (Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (D : ℕ → ℕ) (J K : ∀ j, (T.level j).2.V.IdealSheafData)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.comap_isEffectiveCartier_and_support_subset (hTr : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K) (k : ℕ) (hk : k < L) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((J k).comap (T.ν k)) ∧
      (((J k).comap (T.ν k)).support : Set (T.level (k + 1)).2.V) ⊆ (T.level (k + 1)).2.π.support := by
  obtain ⟨-, hSB, hAd, hW, hN, -, hπ, -⟩ := hT k hk
  have hBS := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.supOnBallsIdeal_ballStable p _ (T.level k).2 _ _ _ hSB
  refine ⟨(((hTr (T.level k).1).2.2.2.1 (Θ k) (T.level k).2 (J k) (K k) hBS hAd hW).2.2 _ (T.ν k) hN).2.1, ?_⟩
  rw [hπ, Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
  intro x hx
  exact hSB.2.1 hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.rootOrder_stage_eq (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K) : ∀ k, k ≤ L → (T.level k).2.r0 = X0.r0
  | 0, _ => rfl
  | k + 1, hk => by
    obtain ⟨-, -, -, -, -, -, -, -, hr, -⟩ := hT k (by omega)
    rw [hr, rootOrder_stage_eq hT k (by omega)]

end

section
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.schwarz_bound_on_ball (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.SchwarzLemmaOnCharts.{u} p) {V : Scheme.{u}} (I : V.IdealSheafData) (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (γ : Fin χ.n → ℕ) (j : χ.S →+* WittVector p O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hrad : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)) : ℝ) < 1) (s : ℝ) (hs0 : 0 ≤ s)
    (hs : ∀ j'' : χ.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j'' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j'' → (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j'' : ℝ) < 1 →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j'' I ≤ s) :
    ∀ r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.ballNormValues Vp χ γ j I,
      r ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j I) (s * (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)) : ℝ)) := by
  rintro r ⟨j'', hj'', hc, hd, rfl⟩
  exact (hS V I O Vp hAC hF χ j j'' hj hj'' hc (hd.trans_lt hrad) s hs).trans
    (max_le_max le_rfl (mul_le_mul_of_nonneg_left hd hs0))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.pow_mem_chartIdeal_of_pow_le {V : Scheme.{u}} {π I : V.IdealSheafData} (M : ℕ) (h : π ^ M ≤ I) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) {g : χ.S}
    (hg : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ.c)) :
    Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (g ^ M) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c) := by
  obtain ⟨y, hy, hyg⟩ := hg
  refine ⟨y ^ M, ?_, ?_⟩
  swap
  · beta_reduce at hyg ⊢
    exact (map_pow (Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom.hom y M).trans
      ((congrArg (· ^ M) hyg).trans (map_pow _ _ _).symm)
  have h2 : (π.comap χ.c) ^ M ≤ I.comap χ.c := by
    rw [← _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]; exact Scheme.IdealSheafData.comap_mono _ h
  have h3 := Scheme.IdealSheafData.le_def.mp h2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen _)
  rw [Scheme.IdealSheafData.ideal_pow] at h3
  exact h3 (Ideal.pow_mem_pow hy M)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.UntiltNormsOnBalls
