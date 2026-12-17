import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RoundSpaceRestriction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RescaledQuotientSeries
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.MonomialsIntegralClosure
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DominationSpectrum
open MvPowerSeries Filter Topology
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.BallPresentations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

theorem exists_one_le_mul_pow_eq_of_lt_one (D : ℕ → ℝ) (B : ℝ → ℝ) (ν : ℕ) {Λ : ℝ} (h0 : 0 ≤ Λ) (h1 : Λ < 1)
    (hD0 : 0 ≤ D 0) (hmono : Monotone D) (hν : ∀ n, ν ≤ n → D n = D ν)
    (hle : ∀ r, 0 ≤ r → r ≤ 1 → ∀ n, D n * r ^ n ≤ B r)
    (hex : ∀ r, 0 ≤ r → r ≤ 1 → ∃ n, D n * r ^ n = B r)
    (hst : ∀ r, Λ < r → r ≤ 1 → B Λ < B r) : ∃ n, 1 ≤ n ∧ D n * Λ ^ n = B Λ := by
  by_contra hno
  push Not at hno
  have hlt : ∀ n, 1 ≤ n → D n * Λ ^ n < B Λ := fun n hn =>
    lt_of_le_of_ne (hle Λ h0 h1.le n) (hno n hn)
  obtain ⟨n₀, hn₀⟩ := hex Λ h0 h1.le
  have hn0 : n₀ = 0 := by
    by_contra h
    exact hno n₀ (Nat.one_le_iff_ne_zero.2 h) hn₀
  subst hn0
  simp only [pow_zero, mul_one] at hn₀
  have hev : ∀ᶠ r in 𝓝 Λ, ∀ n ∈ Finset.Icc 1 ν, D n * r ^ n < B Λ := by
    rw [Filter.eventually_all_finset]
    intro n hn
    have hc : Continuous fun r : ℝ => D n * r ^ n := continuous_const.mul (continuous_pow n)
    exact hc.continuousAt.eventually_lt continuousAt_const (hlt n (Finset.mem_Icc.1 hn).1)
  have hev2 : ∀ᶠ r in 𝓝[>] Λ, (Λ < r ∧ r ≤ 1) ∧ ∀ n ∈ Finset.Icc 1 ν, D n * r ^ n < B Λ := by
    refine Filter.Eventually.and ?_ (nhdsWithin_le_nhds hev)
    have : ∀ᶠ r in 𝓝 Λ, r < 1 := eventually_lt_nhds h1
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds this] with r hr hr1
    exact ⟨hr, hr1.le⟩
  obtain ⟨r, ⟨hΛr, hr1⟩, hsm⟩ := hev2.exists
  have hr0 : 0 ≤ r := h0.trans hΛr.le
  obtain ⟨n, hn⟩ := hex r hr0 hr1
  have hB := hst r hΛr hr1
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp only [pow_zero, mul_one] at hn
    linarith
  by_cases hnν : n ≤ ν
  · have := hsm n (Finset.mem_Icc.2 ⟨hnpos, hnν⟩)
    linarith
  · push Not at hnν
    have hDn : D n = D ν := hν n hnν.le
    have hDν0 : 0 ≤ D ν := hD0.trans (hmono (Nat.zero_le _))
    have hpow : r ^ n ≤ r ^ ν := pow_le_pow_of_le_one hr0 hr1 hnν.le
    have h2 : D n * r ^ n ≤ D ν * r ^ ν := by
      rw [hDn]
      exact mul_le_mul_of_nonneg_left hpow hDν0
    rcases Nat.eq_zero_or_pos ν with hν0 | hνpos
    · rw [hν0, pow_zero, mul_one] at h2
      linarith
    · have := hsm ν (Finset.mem_Icc.2 ⟨hνpos, le_rfl⟩)
      linarith

theorem ne_zero_and_mul_pow_eq_of_le {a Dn BΛ Λ : ℝ} {m n : ℕ} (h0 : 0 ≤ Λ) (h1 : Λ < 1) (hn : 1 ≤ n) (hDpos : 0 < Dn)
    (heq : Dn * Λ ^ n = BΛ) (hm : m ≤ n) (ha : a = Dn) (hle : a * Λ ^ m ≤ BΛ) : m ≠ 0 ∧ a * Λ ^ m = BΛ := by
  subst ha
  refine ⟨?_, le_antisymm hle ?_⟩
  · rintro rfl
    have hp : Λ ^ n < 1 := pow_lt_one₀ h0 h1 (by omega)
    rw [pow_zero, mul_one] at hle
    nlinarith
  · rw [← heq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1.le hm) hDpos.le

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
open Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

theorem exists_isBallPresentation_of_isLogRegular (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') {T : K'} (hv : IsAlgIndepGenerators i ![T]) (π : IdealSheaf k K) {y : Subalgebra k K} (hgood : IsLogRegular π y)
    (hPt : BirationalSubalgebras.IsPoint y) (hπ : π y ⊆ y) : ∃ p, IsBallPresentation i π y ![T] T p := by
  have BF := ExistsRoundCodimDrop.ballTranslationProperties L FC
  have cy := hgood.some
  obtain ⟨τ₀', hL'⟩ := (BF.pt π y cy hPt hπ (BallPresentationCoeffInvariant.exists_mem_ne_zero_of_logCoordinates L.monomialsMemMono hPt hπ cy)).1
  obtain ⟨p'', e'', hb'', -, -⟩ := BF.ex i T _ _ τ₀' hv hL'.move hL'.tr hL'.sep
  exact ⟨p'', (BF.pres_iff i T π y p'').2 ⟨cy, e'', hb''⟩⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.BallPresentations
