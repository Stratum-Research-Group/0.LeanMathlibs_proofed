import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.CoordinateMoves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.JetDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.OmegaBound
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.ThetaBound
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.UntiltNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.UntiltNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.ElementaryBounds
open AlgebraicGeometry CategoryTheory Matrix

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.jetOmega_ge (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p))) (I : V.IdealSheafData) (T : Γ(V, ⊤)) (N m : ℕ)
    (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)) (Tl : χ.S) (g : Fin (m + 1) → χ.S)
    (rr ss : Fin (m + 1) → WittVector p O) (hdec : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsJetDecomposition χ j I T N m Jg Tl g rr ss) (f : Fin (m + 1) → Fin χ.n)
    (hf : StrictMono f) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss).submatrix id f).det ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ j I T N m := by
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro r ⟨-, -, -, -, -, -, -, -, rfl⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_le_one Vp hD _
  · exact ⟨Jg, Tl, g, rr, ss, f, hdec, hf, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.jetTheta_ge (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p))) (I : V.IdealSheafData) (T : Γ(V, ⊤)) (N m : ℕ)
    (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)) (Tl : χ.S) (g : Fin (m + 1) → χ.S)
    (rr ss : Fin (m + 1) → WittVector p O) (hdec : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsJetDecomposition χ j I T N m Jg Tl g rr ss) (f : Fin m → Fin χ.n)
    (hf : StrictMono f) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (Matrix.det (Matrix.of fun a (k : Fin (m + 1)) =>
        Fin.cases (motive := fun _ => WittVector p O) (j Tl ^ (N - 1) * rr a)
          (fun k' => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss a (f k')) k)) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.borderedJetMinorNorm Vp χ j I T N m := by
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro r ⟨-, -, -, -, -, -, -, -, rfl⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_le_one Vp hD _
  · exact ⟨Jg, Tl, g, rr, ss, f, hdec, hf, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.lift_of_monomial_form {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O) (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    {τ : Fin n → O} (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C j τ) {k : Fin n} (hk : k ∈ C.xs) {r : ℕ} {v : S} {Tl : S}
    (he : Tl = C.coord k ^ r * v) : ∃ w : WittVector p O, j Tl = WittVector.teichmuller p (τ k ^ r) * (w ^ r * j v) ∧
      IsUnit w := by
  obtain ⟨w, hw, hjt⟩ := hL.1 k hk
  refine ⟨w, ?_, hw⟩
  rw [he, map_mul, map_pow, hjt, mul_pow, map_pow]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.elementary_bounds (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j j' : χ.S →+* WittVector p O) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hP' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j') (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j')
    (hdlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' < 1) (I : V.IdealSheafData) (T : Γ(V, ⊤)) (N m : ℕ) (hN : 2 ≤ N)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T ^ N)
    (Jg' : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)) (Tl : χ.S) (g : Fin (m + 1) → χ.S)
    (rr' ss' : Fin (m + 1) → WittVector p O) (hdec' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsJetDecomposition χ j' I T N m Jg' Tl g rr' ss') :
    (∀ f : Fin (m + 1) → Fin χ.n, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg' g ss').submatrix id f).det ≤
        max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ j I T N m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T ^ N)) ∧
    (∀ f' : Fin m → Fin χ.n, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (Matrix.det (Matrix.of fun a (k : Fin (m + 1)) =>
        Fin.cases (motive := fun _ => WittVector p O) (j' Tl ^ (N - 1) * rr' a)
          (fun k' => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg' g ss' a (f' k')) k)) ≤
        max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.borderedJetMinorNorm Vp χ j I T N m) (max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T ^ (N - 1) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T ^ N)
          (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T ^ N * max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ j I T N m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T ^ N)))) := by
  have hP0 := hP
  have hP'0 := hP'
  obtain ⟨⟨τ, hL⟩, hD⟩ := hP
  obtain ⟨⟨τ', hL'⟩, hD'⟩ := hP'
  obtain ⟨hGG', hTl, ⟨k, hk, r, v, hv, he⟩, hgI, hdj'⟩ := hdec'
  set t := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T with ht
  set ξ := j (χ.C.equation p) with hξdef
  set ξ' := j' (χ.C.equation p) with hξ'def
  set θ := τ k ^ r with hθ
  have hvθ : Vp.v θ = t := by rw [ht, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.functionNorm_eq_of_adapted Vp χ j hD T hL hk hv hTl he, hθ, map_pow]
  have hvc0 : Vp.v (θ ^ N) = t ^ N := by rw [map_pow, hvθ]
  obtain ⟨w, hjTl, hw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.lift_of_monomial_form χ.C j Vp hL hk he
  obtain ⟨w', hjTl', hw'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.lift_of_monomial_form χ.C j' Vp hL' hk he
  obtain ⟨hvk, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.coords_move Vp χ.C j j' hL hL' hD' hdlt hk
  obtain ⟨u0, hu0⟩ := Vp.dvd_of_le (τ' k) (τ k) hvk.le
  set c1 := WittVector.teichmuller p (θ ^ (N - 1)) with hc1
  set e := WittVector.teichmuller p θ with he'
  set c0 := WittVector.teichmuller p (θ ^ N) with hc0def
  have hc0 : c0 = c1 * e := by
    rw [hc0def, hc1, he', ← map_mul, ← pow_succ, Nat.sub_add_cancel (by omega)]
  set 𝔞 := Ideal.span ({c0, ξ} : Set (WittVector p O)) with h𝔞def
  have hu := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormSymmUltrametric Vp ξ' ξ hD' hD
  have hb1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' ξ ≤ t ^ N :=
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartEquationNormLeDist Vp χ.n χ.S hAC χ.C j j' τ τ' hL hL' hS hdlt).trans
      (mul_le_of_le_one_left zero_le (Vp.le_one _))).trans hd
  have hξin : ξ ∈ Ideal.span ({c0, ξ'} : Set (WittVector p O)) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_le_iff Vp hD' ξ (θ ^ N)).mp (hvc0 ▸ hb1)
  have hc0a : c0 ∈ 𝔞 := Ideal.subset_span (Set.mem_insert _ _)
  have hξ'in : ξ' ∈ 𝔞 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_le_iff Vp hD ξ' (θ ^ N)).mp (by rw [hvc0, hu.1]; exact hb1)
  have hle : 𝔞 ≤ Ideal.span ({c0, ξ'} : Set (WittVector p O)) := by
    rw [h𝔞def, Ideal.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact hξin
  have hge : Ideal.span ({c0, ξ'} : Set (WittVector p O)) ≤ 𝔞 := by
    rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hc0a
    · exact hξ'in
  have h𝔞 : ∀ x ∈ 𝔞, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' x ≤ t ^ N := fun x hx => hvc0 ▸ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_le_iff Vp hD' x (θ ^ N)).mpr (hle hx)
  have htr : ∀ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' x ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x) (t ^ N) := fun x =>
    (hu.2 x).trans (max_le_max le_rfl (by rw [hu.1]; exact hb1))
  have hsmall : ∀ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' x ≤ t ^ N → x ∈ 𝔞 := fun x hx =>
    hge ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_le_iff Vp hD' x (θ ^ N)).mp (hvc0 ▸ hx))
  have hdiff : ∀ s, j s - j' s ∈ 𝔞 := by
    intro s
    rw [← neg_sub]
    exact neg_mem (hsmall _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_sub_le Vp hAC χ j j' hP0 hP'0 hS hdlt s).trans hd))
  obtain ⟨η, hηn, hηt⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.exists_displacement Vp hAC χ j j' hP0 hP'0 hS hdlt
  have hη𝔞 : ∀ i, η i ∈ 𝔞 := fun i => hsmall _ ((hηn i).trans hd)
  obtain ⟨J, hJ⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) χ.n χ.S χ.C j).1
  obtain ⟨aa, bb, q0, ss, hdj, hrow⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.jet_decomposition χ.C j j' J Jg' hJ hGG' c0 η hη𝔞 hηt hdiff g ss'
    (fun a => j' Tl ^ (N - 1) * rr' a) hdj'
  set X' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg' g ss' with hX'
  set X := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C J g ss with hX
  set B : Matrix (Fin χ.n) (Fin χ.n) (WittVector p O) :=
    (1 : Matrix (Fin χ.n) (Fin χ.n) (WittVector p O)) - Matrix.of fun i k => bb i * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J (χ.C.equation p) k with hB
  have hΔ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' B.det = 1 := by
    set π₀ := ∏ i, τ i ^ χ.C.α i
    have hmem : B.det - (1 : Matrix (Fin χ.n) (Fin χ.n) (WittVector p O)).det ∈
        Ideal.span {WittVector.teichmuller p π₀} := by
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.det_sub_mem
      intro a b
      simp only [hB, Matrix.sub_apply, Matrix.of_apply, sub_sub_cancel_left]
      exact neg_mem (Ideal.mul_mem_left _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.linearPart_fibreFunction_mem Vp χ.C j hL J hJ b))
    rw [Matrix.det_one] at hmem
    have hmem2 : B.det - 1 ∈ Ideal.span ({WittVector.teichmuller p π₀, ξ'} : Set (WittVector p O)) :=
      Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hmem
    have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' (B.det - 1) < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' 1 := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_of_isUnit Vp hD' isUnit_one]
      exact lt_of_le_of_lt ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_le_iff Vp hD' _ π₀).mpr hmem2) hL.2.2
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_eq_of_sub_lt Vp hD' hlt, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_of_isUnit Vp hD' isUnit_one]
  have hU : IsUnit (w ^ r * j v) := (hw.pow r).mul (hv.map j)
  set ρ' : Fin (m + 1) → WittVector p O :=
    fun a => (WittVector.teichmuller p (u0 ^ r) * (w' ^ r * j' v)) ^ (N - 1) * rr' a with hρ'
  set ρ : Fin (m + 1) → WittVector p O := fun a => ρ' a + e * (∑ i, X' a i * aa i + c0 * q0 a) with hρ
  set rr : Fin (m + 1) → WittVector p O := fun a => (↑hU.unit⁻¹ : WittVector p O) ^ (N - 1) * ρ a with hrr
  have hcol' : ∀ a, j' Tl ^ (N - 1) * rr' a = c1 * ρ' a := by
    intro a
    rw [hjTl', hu0, hc1, hρ', mul_pow, map_pow, map_pow, hθ]
    simp only [mul_pow, map_mul, map_pow]
    ring
  have hcolj : ∀ a, j Tl ^ (N - 1) * rr a = c1 * ρ a := by
    intro a
    have hinv : (w ^ r * j v) * ↑hU.unit⁻¹ = 1 := hU.mul_val_inv
    rw [hjTl, hrr, hc1, map_pow, mul_pow]
    simp only
    calc WittVector.teichmuller p (τ k ^ r) ^ (N - 1) * (w ^ r * j v) ^ (N - 1) *
          ((↑hU.unit⁻¹ : WittVector p O) ^ (N - 1) * ρ a)
        = WittVector.teichmuller p (τ k ^ r) ^ (N - 1) * ((w ^ r * j v) * ↑hU.unit⁻¹) ^ (N - 1) * ρ a := by ring
      _ = _ := by rw [hinv, one_pow, mul_one]
  have hdecJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsJetDecomposition χ j I T N m J Tl g rr ss := by
    refine ⟨hJ, hTl, ⟨k, hk, r, v, hv, he⟩, hgI, fun a => ?_⟩
    rw [hdj a, hcolj a]
    simp only [hρ]
    rw [hcol' a, hc0]; ring
  have hG : ∀ F : Fin (m + 1) → Fin χ.n, StrictMono F → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (X.submatrix id F).det ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ j I T N m :=
    fun F hF => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.jetOmega_ge Vp χ j hD I T N m J Tl g rr ss hdecJ F hF
  refine ⟨fun f => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.omega_bound Vp hD hD' (t ^ N) _ 𝔞 h𝔞 htr X X' B hΔ hrow hG f, fun f' => ?_⟩
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.theta_bound Vp hD hD' (t ^ N) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ j I T N m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.borderedJetMinorNorm Vp χ j I T N m) 𝔞 h𝔞 htr X X' B hΔ hrow hG
    (θ ^ (N - 1)) e c0 hc0 hc0a (fun a => j Tl ^ (N - 1) * rr a) (fun a => j' Tl ^ (N - 1) * rr' a) ρ ρ' q0 aa
    hcolj hcol' (fun a => rfl) (fun f'' hf'' => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.jetTheta_ge Vp χ j hD I T N m J Tl g rr ss hdecJ f'' hf'') f'
  rwa [map_pow, hvθ] at this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.ElementaryBounds
