import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.NormalizedChartIdeals.FractionRingDiagonal
import Desingularization.FunctorialResolution.ChainConstruction.NormalizedChartSets
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.NormalizedChartIdeals

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution

section

variable (k : Type u) [Field k] [PerfectField k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  [IsLocalization (nonZeroDivisors A) K]

theorem weightedFittingIdeal_eq_normalizedChartIdeal (hft : Algebra.FiniteType k A) (hred : IsReduced A) (𝔠 IS : Ideal A) (Q : BigradedData A K)
    (hR : IsReesData Q 𝔠 IS) (s : Finset ℕ) (e : ℕ → K) (hD : IsDimensionDecomposition k Q s e) {n n' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    weightedFittingIdeal k Q h₁ h₂ s e = normalizedChartIdeal k Q h₁ h₂ := by
  have hT := rees_chart_exceptionalGenerator_mem_nonZeroDivisors (Q := Q) h₁ h₂
  have hfacts := chartFittingIdeal_idempotent_facts k hft hred 𝔠 IS Q hR s e hD h₁ h₂
  have hidem : ∀ D ∈ s, IsIdempotentElem
      (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (degreeZeroElement Q (e D))) := by
    intro D hDs
    obtain ⟨he0, hid⟩ := hD.1 D hDs
    rw [degreeZeroElem_eq_elem he0]
    exact (isIdempotentElem_elem he0 hid).map _
  have hsum : ∑ D ∈ s, algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (degreeZeroElement Q (e D)) = 1 := by
    rw [← RingHom.map_finsetSum, sum_degreeZeroElem_eq_one k hD, map_one]
  unfold weightedFittingIdeal normalizedChartIdeal
  exact sum_idempotent_fitting_eq_span_mul_sup_annihilator s _ _ _ hT hidem hsum
    (fun D hDs => (hfacts D hDs).1) (fun D hDs => (hfacts D hDs).2)

theorem exists_chartParameter_pow_mem_weightedFittingIdeal (hft : Algebra.FiniteType k A) (hred : IsReduced A) (𝔠 IS : Ideal A) (Q : BigradedData A K)
    (hR : IsReesData Q 𝔠 IS) (s : Finset ℕ) (e : ℕ → K) (hD : IsDimensionDecomposition k Q s e) {n n' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    ∃ N : ℕ, Q.chartParameter h₁ h₂ ^ N ∈ weightedFittingIdeal k Q h₁ h₂ s e := by
  have hfacts := chartFittingIdeal_idempotent_facts k hft hred 𝔠 IS Q hR s e hD h₁ h₂
  have hidem : ∀ D ∈ s, IsIdempotentElem
      (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (degreeZeroElement Q (e D))) := by
    intro D hDs
    obtain ⟨he0, hid⟩ := hD.1 D hDs
    rw [degreeZeroElem_eq_elem he0]
    exact (isIdempotentElem_elem he0 hid).map _
  have hsum : ∑ D ∈ s, algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (degreeZeroElement Q (e D)) = 1 := by
    rw [← RingHom.map_finsetSum, sum_degreeZeroElem_eq_one k hD, map_one]
  unfold weightedFittingIdeal
  exact exists_pow_mem_sum_span_idempotent_mul s _ _ _ hidem hsum (fun D hDs => (hfacts D hDs).2)

private theorem awayToFraction_algebraMap_mul_invSelf_pow (f : A) (hf : f ∈ nonZeroDivisors A) (x : K) (j : ℕ) :
    awayToFraction f hf (algebraMap K (Localization.Away (algebraMap A K f)) x *
      IsLocalization.Away.invSelf (algebraMap A K f) ^ j) = x * Ring.inverse (algebraMap A K f) ^ j := by
  have hu : IsUnit (algebraMap A K f) := IsLocalization.map_units K (⟨f, hf⟩ : nonZeroDivisors A)
  have h1 : ∀ y : K, awayToFraction f hf (algebraMap K (Localization.Away (algebraMap A K f)) y) = y := by
    intro y
    unfold awayToFraction
    exact IsLocalization.lift_eq _ _
  have h2 : algebraMap A K f * awayToFraction f hf (IsLocalization.Away.invSelf (algebraMap A K f)) = 1 := by
    have h := congrArg (awayToFraction f hf) (algebraMap_mul_invSelf_eq_one (K := K) f)
    rwa [map_mul, h1, map_one] at h
  have h3 : awayToFraction f hf (IsLocalization.Away.invSelf (algebraMap A K f)) = Ring.inverse (algebraMap A K f) := by
    calc awayToFraction f hf (IsLocalization.Away.invSelf (algebraMap A K f))
        = (Ring.inverse (algebraMap A K f) * algebraMap A K f) *
            awayToFraction f hf (IsLocalization.Away.invSelf (algebraMap A K f)) := by
          rw [Ring.inverse_mul_cancel _ hu, one_mul]
      _ = Ring.inverse (algebraMap A K f) := by rw [mul_assoc, h2, mul_one]
  rw [map_mul, map_pow, h1, h3]

theorem normalizedChartSet_eq_image (hft : Algebra.FiniteType k A) (hred : IsReduced A) (𝔠 IS : Ideal A) (Q : BigradedData A K)
    (hR : IsReesData Q 𝔠 IS) (s : Finset ℕ) (e : ℕ → K) (hD : IsDimensionDecomposition k Q s e) {c c' : A}
    (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)) (hc𝔠 : c ∈ 𝔠)
    (hc'𝔠 : c' ∈ 𝔠 * IS) (hnz : c * c' ∈ nonZeroDivisors A)
    (ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc') (hρ : IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ) :
    normalizedChartSet k Q c c' hc hc' = normalizedChartImage k Q 𝔠 IS s e hc hc' hnz ρ := by
  have hW := weightedFittingIdeal_eq_normalizedChartIdeal k hft hred 𝔠 IS Q hR s e hD hc hc'
  have hf : c * c' ∈ 𝔠 * (𝔠 * IS) := Ideal.mul_mem_mul hc𝔠 hc'𝔠
  obtain ⟨-, hval, -⟩ := hρ
  ext z
  constructor
  · rintro ⟨j, x, hx, rfl, hin⟩
    have hy : algebraMap K (Localization.Away (algebraMap A K (c * c'))) x *
        IsLocalization.Away.invSelf (algebraMap A K (c * c')) ^ j ∈
          _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') :=
      (mem_normalizedBlowupChart_iff' _ _ hf _).2 ⟨j, x, (mem_diagonal_iff_integralOver_pow hR j x).1 hx, rfl⟩
    refine ⟨⟨_, hy⟩, ?_, awayToFraction_algebraMap_mul_invSelf_pow (c * c') hnz x j⟩
    show ρ ⟨_, hy⟩ ∈ weightedFittingIdeal k Q hc hc' s e
    rw [hval j x hx ⟨_, hy⟩ rfl, hW]
    exact hin
  · rintro ⟨y, hyW, rfl⟩
    obtain ⟨j, x, hxI, hyx⟩ := (mem_normalizedBlowupChart_iff' _ _ hf (y : Localization.Away (algebraMap A K (c * c')))).1 y.2
    have hx : x ∈ Q.piece (j, j) := (mem_diagonal_iff_integralOver_pow hR j x).2 hxI
    refine ⟨j, x, hx, ?_, ?_⟩
    · show awayToFraction (c * c') hnz (y : Localization.Away (algebraMap A K (c * c'))) = _
      rw [hyx]
      exact awayToFraction_algebraMap_mul_invSelf_pow (c * c') hnz x j
    · rw [← hval j x hx y hyx, ← hW]
      exact hyW

end

theorem normalizedChartSet_eq_and_diagonal_eq : NormalizedChartSetsAgree.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ hft hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hD _ _
    mc cc hcc _ c c' hc hc' hc𝔠 hc'𝔠 hnz ρ hρe
  exact ⟨normalizedChartSet_eq_image k hft hred 𝔠 IS Q hR s e hD hc hc' hc𝔠 hc'𝔠 hnz ρ hρe,
    diagonalFractionSet_eq_blowupChartAlgebra hR cc hcc hc𝔠 hc'𝔠 hnz⟩

theorem exists_pow_subset_normalizedChartImage : NormalizedChartSetContainsPower.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ hft hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hD _ _
    mc cc hcc _ c c' hc hc' hc𝔠 hc'𝔠 hnz ρ hρe
  obtain ⟨N, hN⟩ := exists_chartParameter_pow_mem_weightedFittingIdeal k hft hred 𝔠 IS Q hR s e hD hc hc'
  rw [weightedFittingIdeal_eq_normalizedChartIdeal k hft hred 𝔠 IS Q hR s e hD hc hc'] at hN
  refine ⟨N, fun a ha => ?_⟩
  rw [← normalizedChartSet_eq_image k hft hred 𝔠 IS Q hR s e hD hc hc' hc𝔠 hc'𝔠 hnz ρ hρe]
  have ha0 : algebraMap A K a ∈ Q.piece (0, 0) :=
    (mem_reesGradedPiece_iff hR (0, 0) _).2 (by
      simpa using (isIntegralOverIdeal_algebraMap_of_mem (K := K) (I := (⊤ : Ideal A)) Submodule.mem_top))
  refine ⟨0, algebraMap A K a, ha0, by simp, ?_⟩
  have hgen : Q.generator ha0 = algebraMap A Q.bigradedAlgebra a := Subtype.ext rfl
  have hmap : algebraMap A (Q.Chart hc hc') a ∈ Ideal.span {Q.chartParameter hc hc' ^ N} := by
    rw [← Ideal.span_singleton_pow, ← map_centerIdeal_reesChart_eq_span_exceptionalGenerator hc hc' hR, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ ha
  have hle : Ideal.span {Q.chartParameter hc hc' ^ N} ≤ normalizedChartIdeal k Q hc hc' :=
    (Ideal.span_singleton_le_iff_mem _).2 hN
  rw [pow_zero, mul_one, hgen, ← IsScalarTower.algebraMap_apply]
  exact hle hmap

end Desingularization.FunctorialResolution.NormalizedChartIdeals
