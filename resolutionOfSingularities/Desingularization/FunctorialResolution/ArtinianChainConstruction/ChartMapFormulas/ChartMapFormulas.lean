import Desingularization.FunctorialResolution.ArtinianChainConstruction.AwayLifts
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.FittingDimension
import Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedChartRegularity
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.ReesPowerMembership
import Desingularization.FunctorialResolution.BlowupChartTransport.ChartPointEquations
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.FunctorialResolution.KaehlerRank.BlowupChartAlgebras
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PointLifting.GradedPowers
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMapFormulas.ChartMapFormulas
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {𝔈 : Submodule A K} {IS : Ideal A} {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K}
  {c c' : K}

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMapFormulas.exists_chart_repr (hR : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) (hc𝔈 : c ∈ 𝔈) (hc'𝔈 : c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)
    (r : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c')) :
    ∃ (j : ℕ) (x : K) (_ : x ∈ Q.piece (j, j)), (r : Localization.Away (c * c')) =
      algebraMap K _ x * IsLocalization.Away.invSelf (c * c') ^ j := by
  obtain ⟨j, x, hint, hr⟩ := (_root_.Desingularization.FunctorialResolution.KaehlerRank.mem_normalizedBlowupChartAway_iff (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS))
    (Submodule.mul_mem_mul hc𝔈 hc'𝔈) (r : Localization.Away (c * c'))).1 r.2
  exact ⟨j, x, (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.mem_diagonal_piece_iff_isIntegralOver _ _ Q 𝔈 IS hR j x).2 hint, hr⟩

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMapFormulas.chartMap_apply_eq (hR : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)) (hc𝔈 : c ∈ 𝔈)
    (hc'𝔈 : c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) (hu : IsUnit (c * c'))
    {ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc'} (hXX : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ)
    (r : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c')) :
    ∃ (j : ℕ) (x : K) (hx : x ∈ Q.piece (j, j)),
      ρ r = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j ∧
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (r : Localization.Away (c * c')) = x * Ring.inverse (c * c') ^ j := by
  obtain ⟨j, x, hx, hr⟩ := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMapFormulas.exists_chart_repr hR hc𝔈 hc'𝔈 r
  exact ⟨j, x, hx, hXX.2.1 j x hx r hr, by rw [hr]; exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.awayLift_algebraMap_mul_invSelf_pow (c * c') hu x j⟩

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMapFormulas.chartAwayLift_algebraMap (hu : IsUnit (c * c')) (g : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c'))
    (hgu : IsUnit (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c')))) (z : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c')) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions 𝔈 IS c c' hu g hgu (algebraMap _ (Localization.Away g) z) = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (z : Localization.Away (c * c')) := by
  unfold _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions
  exact IsLocalization.Away.lift_eq _ _ z

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMapFormulas.exists_mul_pow_eq_algebraMap (hu : IsUnit (c * c')) (g : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c'))
    (hgu : IsUnit (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c')))) (y : Localization.Away g) :
    ∃ (r : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c')) (n : ℕ),
      y * algebraMap _ (Localization.Away g) g ^ n = algebraMap _ _ r ∧
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions 𝔈 IS c c' hu g hgu y * _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c')) ^ n =
        _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (r : Localization.Away (c * c')) := by
  obtain ⟨n, r, hspec⟩ := IsLocalization.Away.surj g y
  refine ⟨r, n, hspec, ?_⟩
  have h := congrArg (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions 𝔈 IS c c' hu g hgu) hspec
  rwa [map_mul (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions 𝔈 IS c c' hu g hgu), map_pow (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions 𝔈 IS c c' hu g hgu), _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMapFormulas.chartAwayLift_algebraMap, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMapFormulas.chartAwayLift_algebraMap] at h

set_option maxHeartbeats 2400000 in
theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMapFormulas.chartMap_awayMap_mul_eq (hR : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)) (hc𝔈 : c ∈ 𝔈)
    (hc'𝔈 : c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) (hu : IsUnit (c * c'))
    {ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc'} (hXX : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ)
    (g : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c'))
    (hgu : IsUnit (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c')))) (y : Localization.Away g) {ν : ℕ × ℕ}
    {xa xb : K} (ha : xa ∈ Q.piece ν) (hb : xb ∈ Q.piece ν) (hy : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions 𝔈 IS c c' hu g hgu y * xb = xa) :
    Localization.awayMap ρ g y *
        algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (algebraMap Q.bigradedAlgebra _ (Q.generator hb)) =
      algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (algebraMap Q.bigradedAlgebra _ (Q.generator ha)) := by
  obtain ⟨r, n, hspec, e1⟩ := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMapFormulas.exists_mul_pow_eq_algebraMap hu g hgu y
  obtain ⟨j, x, hx, hρr, hKr⟩ := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMapFormulas.chartMap_apply_eq hR hc hc' hc𝔈 hc'𝔈 hu hXX r
  obtain ⟨i, xg, hxg, hρg, hKg⟩ := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMapFormulas.chartMap_apply_eq hR hc hc' hc𝔈 hc'𝔈 hu hXX g
  rw [hKr, hKg] at e1
  set H := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions 𝔈 IS c c' hu g hgu y
  set Di := Ring.inverse (c * c')
  have e3 : (c * c') * Di = 1 := Ring.mul_inverse_cancel _ hu
  have e3j : (c * c') ^ j * Di ^ j = 1 := by rw [← mul_pow, e3, one_pow]
  have e3in : (c * c') ^ (i * n) * Di ^ (i * n) = 1 := by rw [← mul_pow, e3, one_pow]
  have hK : x * xb * (c * c') ^ (i * n) = xg ^ n * xa * (c * c') ^ j := by
    linear_combination (-(xb * (c * c') ^ j * (c * c') ^ (i * n))) * e1 - (x * xb * (c * c') ^ (i * n)) * e3j +
      (H * xg ^ n * xb * (c * c') ^ j) * e3in + (xg ^ n * (c * c') ^ j) * hy
  set WS : Q.bigradedAlgebra := Q.generator hc * Q.generator hc' with hWS
  have eS : Q.generator hx * Q.generator hb * WS ^ (i * n) = Q.generator hxg ^ n * Q.generator ha * WS ^ j := by
    apply Subtype.ext
    simp only [hWS, MulMemClass.coe_mul, SubmonoidClass.coe_pow, _root_.Desingularization.FunctorialResolution.BlowupChartTransport.coe_gradedElement, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_pow]
    congr 1
    · ext <;> simp [smul_eq_mul] <;> (try ring)
  set ιc := algebraMap Q.bigradedAlgebra (Q.Chart hc hc')
  set iw : Q.Chart hc hc' := IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc')
  have w : ιc WS * iw = 1 := IsLocalization.Away.mul_invSelf (S := Q.Chart hc hc') (Q.generator hc * Q.generator hc')
  have wj : (ιc WS * iw) ^ j = 1 := by rw [w, one_pow]
  have win : (ιc WS * iw) ^ (i * n) = 1 := by rw [w, one_pow]
  have eS' := congrArg ιc eS
  simp only [map_mul, map_pow] at eS'
  have hch : ρ r * ιc (Q.generator hb) = ρ g ^ n * ιc (Q.generator ha) := by
    rw [hρr, hρg]
    linear_combination (iw ^ j * iw ^ (i * n)) * eS' - (ιc (Q.generator hx) * ιc (Q.generator hb) * iw ^ j) * win +
      (ιc (Q.generator hxg) ^ n * ιc (Q.generator ha) * iw ^ (i * n)) * wj
  set ιL := algebraMap (Q.Chart hc hc') (Localization.Away (ρ g))
  have hY := congrArg (Localization.awayMap ρ g) hspec
  rw [map_mul (Localization.awayMap ρ g), map_pow (Localization.awayMap ρ g), _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.awayMap_algebraMap,
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.awayMap_algebraMap] at hY
  have f := congrArg ιL hch
  rw [map_mul ιL, map_mul ιL, map_pow ιL] at f
  have u : ιL (ρ g) * IsLocalization.Away.invSelf (ρ g) = 1 :=
    IsLocalization.Away.mul_invSelf (S := Localization.Away (ρ g)) (ρ g)
  have un : (ιL (ρ g) * IsLocalization.Away.invSelf (ρ g)) ^ n = 1 := by rw [u, one_pow]
  linear_combination (IsLocalization.Away.invSelf (ρ g) ^ n * ιL (ιc (Q.generator hb))) * hY +
    IsLocalization.Away.invSelf (ρ g) ^ n * f +
    (ιL (ιc (Q.generator ha)) - Localization.awayMap ρ g y * ιL (ιc (Q.generator hb))) * un

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMapFormulas.exists_degree_ratio_repr_of_chartMap (hR : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)) (hc𝔈 : c ∈ 𝔈)
    (hc'𝔈 : c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) (hu : IsUnit (c * c'))
    {ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc'} (hXX : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ)
    (g : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c'))
    (hgu : IsUnit (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c')))) (y : Localization.Away g) :
    ∃ (ν : ℕ × ℕ) (xa xb : K) (_ : xa ∈ Q.piece ν) (hb : xb ∈ Q.piece ν),
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions 𝔈 IS c c' hu g hgu y * xb = xa ∧ ∃ (m : ℕ) (w : Q.Chart hc hc'), IsUnit w ∧
        algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb) = ρ g ^ m * w := by
  obtain ⟨r, n, _, e1⟩ := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMapFormulas.exists_mul_pow_eq_algebraMap hu g hgu y
  obtain ⟨j, x, hx, _, hKr⟩ := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMapFormulas.chartMap_apply_eq hR hc hc' hc𝔈 hc'𝔈 hu hXX r
  obtain ⟨i, xg, hxg, hρg, hKg⟩ := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMapFormulas.chartMap_apply_eq hR hc hc' hc𝔈 hc'𝔈 hu hXX g
  rw [hKr, hKg] at e1
  set H := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions 𝔈 IS c c' hu g hgu y
  set Di := Ring.inverse (c * c')
  have e3 : (c * c') * Di = 1 := Ring.mul_inverse_cancel _ hu
  have e3j : (c * c') ^ j * Di ^ j = 1 := by rw [← mul_pow, e3, one_pow]
  have e3in : (c * c') ^ (i * n) * Di ^ (i * n) = 1 := by rw [← mul_pow, e3, one_pow]
  have hDM : (c * c') ∈ Q.piece (1, 1) := _root_.Desingularization.FunctorialResolution.PointLifting.mul_mem_graded Q hc hc'
  have hb : xg ^ n * (c * c') ^ j ∈ Q.piece (i * n + j, i * n + j) := _root_.Desingularization.FunctorialResolution.PointLifting.mul_mem_graded Q (_root_.Desingularization.FunctorialResolution.BlowupChartTransport.pow_mem_diagonal_piece Q hxg n) (_root_.Desingularization.FunctorialResolution.PointLifting.pow_mem_graded_diag Q hDM j)
  have ha : x * (c * c') ^ (i * n) ∈ Q.piece (i * n + j, i * n + j) :=
    _root_.Desingularization.FunctorialResolution.BlowupChartTransport.mem_gradedPiece_cast Q (_root_.Desingularization.FunctorialResolution.PointLifting.mul_mem_graded Q hx (_root_.Desingularization.FunctorialResolution.PointLifting.pow_mem_graded_diag Q hDM (i * n))) (by rw [Nat.add_comm j])
  set WS : Q.bigradedAlgebra := Q.generator hc * Q.generator hc' with hWS
  set ιc := algebraMap Q.bigradedAlgebra (Q.Chart hc hc')
  set iw : Q.Chart hc hc' := IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc')
  refine ⟨_, _, _, ha, hb, ?_, n, ιc WS ^ (i * n + j),
    (IsLocalization.Away.algebraMap_isUnit (S := Q.Chart hc hc') (Q.generator hc * Q.generator hc')).pow _, ?_⟩
  · linear_combination ((c * c') ^ (i * n) * (c * c') ^ j) * e1 - (H * xg ^ n * (c * c') ^ j) * e3in +
      (x * (c * c') ^ (i * n)) * e3j
  · have eS : Q.generator hb = Q.generator hxg ^ n * WS ^ j := by
      apply Subtype.ext
      simp only [hWS, MulMemClass.coe_mul, SubmonoidClass.coe_pow, _root_.Desingularization.FunctorialResolution.BlowupChartTransport.coe_gradedElement, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_pow]
      congr 1
      · ext <;> simp [smul_eq_mul] <;> (try ring)
    have w : ιc WS * iw = 1 := IsLocalization.Away.mul_invSelf (S := Q.Chart hc hc') (Q.generator hc * Q.generator hc')
    have win : (ιc WS * iw) ^ (i * n) = 1 := by rw [w, one_pow]
    have eb := congrArg ιc eS
    simp only [map_mul, map_pow] at eb
    rw [hρg]
    linear_combination eb - (ιc (Q.generator hxg) ^ n * ιc WS ^ j) * win

end

end

section

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.chartMap_awayMap_mul_of_awayLift_mul : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.AwayLiftCompatibleWithChart.{u} := fun _ _ _ _ _ _ _ _ hR _ _ hc hc' hc𝔈 hc'𝔈 hu _ hXX g hgu y _ _ _ ha hb hy =>
  _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMapFormulas.chartMap_awayMap_mul_eq hR hc hc' hc𝔈 hc'𝔈 hu hXX g hgu y ha hb hy

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.exists_degree_ratio_repr : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.AwayLiftFactorsThroughChart.{u} := fun _ _ _ _ _ _ _ _ hR _ _ hc hc' hc𝔈 hc'𝔈 hu _ hXX g hgu y =>
  _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMapFormulas.exists_degree_ratio_repr_of_chartMap hR hc hc' hc𝔈 hc'𝔈 hu hXX g hgu y

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMapFormulas.ChartMapFormulas
