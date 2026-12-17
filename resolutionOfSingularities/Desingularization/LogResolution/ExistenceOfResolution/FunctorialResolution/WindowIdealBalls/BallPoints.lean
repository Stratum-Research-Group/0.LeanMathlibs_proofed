import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.DistancePreservation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists.TeichmullerSpans
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.TeichmullerCorrespondence
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametric
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametricSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.BallPoints
open AlgebraicGeometry NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.quotientLiftOfCharP {S : Type u} [CommRing S] (τ : S →+* O) : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* O :=
  Ideal.Quotient.lift (Ideal.span {((p : ℕ) : S)}) τ fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_natCast, CharP.cast_eq_zero, mul_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.tiltPointChartHom_quotientLiftOfCharP {S : Type u} [CommRing S] (τ : S →+* O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.quotientLiftOfCharP τ) = τ := by
  ext s
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.exists_corresponding_tilt_point (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hac : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) :
    ∃ τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) := by
  obtain ⟨⟨τ₀, hL⟩, hD⟩ := hj
  have hsh := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed Vp hac (j (χ.C.equation p)) hD
  choose σ hσ using fun i => hsh (j (χ.C.coord i))
  obtain ⟨τ, -, hc, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondenceExists_of_untiltNormIsValuation Vp χ.n χ.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd Vp)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift Vp χ.n χ.S) hac χ.C j τ₀ σ hL hD hσ
  exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.quotientLiftOfCharP τ, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.tiltPointChartHom_quotientLiftOfCharP]; exact hc⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.exists_chartUntiltPoint_of_isTiltPoint (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (τ : χ.S →+* O)
    (ht : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp χ.C τ) : ∃ k : χ.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ k ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C k τ := by
  obtain ⟨k, hk, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) χ.n χ.S χ.C τ
  obtain ⟨hL, hD⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift Vp χ.n χ.S χ.C τ k ht hk
  exact ⟨k, ⟨⟨_, hL⟩, hD⟩, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.corresponds_of_isTeichmullerLift Vp χ.C τ k ht hk).1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.untiltNorm_prod_pow (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) {n : ℕ}
    (f : Fin n → WittVector p O) (e : Fin n → ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (∏ i, f i ^ e i) = ∏ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (f i) ^ e i := by
  obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hD
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ 1 = 1 := hunit 1 isUnit_one
  have hpow : ∀ (x : WittVector p O) (k : ℕ), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (x ^ k) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x ^ k := by
    intro x k
    induction k with
    | zero => simp [h1]
    | succ k ih => rw [pow_succ, hmul, ih, pow_succ]
  classical
  have key : ∀ s : Finset (Fin n),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (∏ i ∈ s, f i ^ e i) = ∏ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (f i) ^ e i := by
    intro s
    refine Finset.induction_on s (by simp [h1]) ?_
    intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hmul, hpow, ih]
  exact key _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.untiltNorm_radius_eq (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (r0 : ℕ) (hr : 1 ≤ r0)
    (γ : Fin n → ℕ) (hα : ∀ i, C.α i = r0 * γ i) (j : S →+* WittVector p O) (τ : S →+* O)
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (C.equation p)))
    (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp C j τ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (C.equation p)) (j (∏ l, C.coord l ^ γ l)) = Vp.v (τ (∏ l, C.coord l ^ γ l)) := by
  obtain ⟨hT, -, -, -, -, -, -, -, -, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hD
  obtain ⟨⟨hx0, hx1⟩, hi, -⟩ := hc
  simp only [map_prod, map_pow]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.untiltNorm_prod_pow Vp hD]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases hl : l ∈ C.xs
  · congr 1
    have hτl : τ (C.coord l) ≠ 0 := by
      intro h0
      apply hx0
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
      refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
      rw [h0, zero_pow]
      have := C.α_pos l hl
      omega
    have hvpos : 0 < Vp.v (τ (C.coord l)) := pos_iff_ne_zero.2 (fun h => hτl (Vp.eq_zero _ h))
    rw [← hT (τ (C.coord l))]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_eq_of_sub_lt Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hD
    rw [hT]
    calc _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (C.equation p)) (j (C.coord l) - WittVector.teichmuller p (τ (C.coord l)))
          ≤ Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) * Vp.v (τ (C.coord l)) := hi l hl
      _ < 1 * Vp.v (τ (C.coord l)) := mul_lt_mul_of_pos_right hx1 hvpos
      _ = _ := one_mul _
  · have h0 : γ l = 0 := by
      have := hα l
      rw [C.α_zero l hl] at this
      exact (Nat.mul_eq_zero.1 this.symm).resolve_left (by omega)
    simp [h0]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.monomialValue_eq_pow {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (r0 : ℕ) (γ : Fin n → ℕ)
    (hα : ∀ i, C.α i = r0 * γ i) (τ : S →+* O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ = (τ (∏ l, C.coord l ^ γ l)) ^ r0 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
  rw [map_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [hα, map_pow, ← pow_mul, mul_comm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.monomialValue_lt (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (r0 : ℕ) (hr : 2 ≤ r0)
    (γ : Fin n → ℕ) (hα : ∀ i, C.α i = r0 * γ i) (τ : S →+* O) (ht : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp C τ) :
    Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) < Vp.v (τ (∏ l, C.coord l ^ γ l)) ∧ Vp.v (τ (∏ l, C.coord l ^ γ l)) ≤ 1 := by
  set ρ := Vp.v (τ (∏ l, C.coord l ^ γ l)) with hρdef
  have he : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) = ρ ^ r0 := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.monomialValue_eq_pow C r0 γ hα τ, map_pow]
  obtain ⟨h0, h1⟩ := ht
  have hρ1 : ρ ≤ 1 := Vp.le_one _
  have hρ0 : ρ ≠ 0 := by
    intro h
    apply h0
    apply Vp.eq_zero
    rw [he, h, zero_pow (by omega)]
  have hρlt : ρ < 1 := by
    rcases hρ1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [he, h, one_pow] at h1
      exact lt_irrefl _ h1
  refine ⟨?_, hρ1⟩
  rw [he]
  calc ρ ^ r0 ≤ ρ ^ 2 := pow_le_pow_of_le_one zero_le hρ1 hr
    _ < ρ ^ 1 := pow_lt_pow_right_of_lt_one₀ (pos_iff_ne_zero.2 hρ0) hρlt (by norm_num)
    _ = ρ := pow_one ρ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.ball_descent (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hac : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (r0 : ℕ)
    (hr : 2 ≤ r0) (γ : Fin χ.n → ℕ) (hα : ∀ i, χ.C.α i = r0 * γ i) (j j' : χ.S →+* WittVector p O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j)
    (hj' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j') (τ τ' : χ.S →+* O) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j τ) (hc' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j' τ')
    (hsc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j')
    (hd : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter Vp τ τ' ∧ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist Vp χ.C τ τ' : ℝ) < Vp.v (τ (∏ l, χ.C.coord l ^ γ l)) := by
  obtain ⟨⟨τ₀, hL⟩, hD⟩ := hj
  obtain ⟨⟨τ₀', hL'⟩, hD'⟩ := hj'
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.untiltNorm_radius_eq Vp χ.C r0 (by omega) γ hα j τ hD hc] at hd
  obtain ⟨hlt, hle1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.monomialValue_lt Vp χ.C r0 hr γ hα τ hc.1
  obtain ⟨hiff, hmax⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.correspondencePreservesDist Vp χ.S hac χ.C j j' τ₀ τ₀' τ τ' hL hL' hD hD' hc hc'
  have hd' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' < Vp.v (τ (∏ l, χ.C.coord l ^ γ l)) := by exact_mod_cast hd
  have hd1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' < 1 := lt_of_lt_of_le hd' hle1
  obtain ⟨hsb, -⟩ := hiff.1 ⟨hsc, hd1⟩
  refine ⟨hsb, ?_⟩
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist Vp χ.C τ τ' ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j') (Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ)) := by
    rw [hmax hsc hd1]; exact le_max_left _ _
  exact_mod_cast lt_of_le_of_lt h1 (max_lt hd' hlt)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.ball_ascent (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hac : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (r0 : ℕ)
    (hr : 2 ≤ r0) (γ : Fin χ.n → ℕ) (hα : ∀ i, χ.C.α i = r0 * γ i) (k k' : χ.S →+* WittVector p O)
    (hk : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ k)
    (hk' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ k') (τ τ' : χ.S →+* O) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C k τ) (hc' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C k' τ')
    (hsb : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter Vp τ τ') (hd : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist Vp χ.C τ τ' : ℝ) < Vp.v (τ (∏ l, χ.C.coord l ^ γ l))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp k k' ∧ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C k k' : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (k (χ.C.equation p)) (k (∏ l, χ.C.coord l ^ γ l)) := by
  obtain ⟨⟨τ₀, hL⟩, hD⟩ := hk
  obtain ⟨⟨τ₀', hL'⟩, hD'⟩ := hk'
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.untiltNorm_radius_eq Vp χ.C r0 (by omega) γ hα k τ hD hc]
  obtain ⟨hlt, hle1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.monomialValue_lt Vp χ.C r0 hr γ hα τ hc.1
  obtain ⟨hiff, hmax⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.correspondencePreservesDist Vp χ.S hac χ.C k k' τ₀ τ₀' τ τ' hL hL' hD hD' hc hc'
  have hd' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist Vp χ.C τ τ' < Vp.v (τ (∏ l, χ.C.coord l ^ γ l)) := by exact_mod_cast hd
  obtain ⟨hsc, hd1⟩ := hiff.2 ⟨hsb, lt_of_lt_of_le hd' hle1⟩
  refine ⟨hsc, ?_⟩
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C k k' ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist Vp χ.C τ τ') (Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ)) := by
    rw [← hmax hsc hd1]; exact le_max_left _ _
  exact_mod_cast lt_of_le_of_lt h1 (max_lt hd' hlt)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.BallPoints
