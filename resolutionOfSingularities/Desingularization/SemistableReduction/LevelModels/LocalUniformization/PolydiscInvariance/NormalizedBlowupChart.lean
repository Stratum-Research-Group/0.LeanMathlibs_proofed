import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MonomialAffineCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChartFromBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

def adjoinQuotients (R₀ : Subalgebra vk.integer K) (T : Set K) (j : K) : Subalgebra vk.integer K :=
  Algebra.adjoin vk.integer ((R₀ : Set K) ∪ (fun f => f / j) '' T)

theorem normalizedBlowupChart_eq_normalization_adjoinQuotients (R₀ : Subalgebra vk.integer K) (T : Set K) (j : K) : normalizedBlowupChart R₀ T j = GlobalPrincipalization.normalization (adjoinQuotients R₀ T j) := rfl

theorem le_adjoinQuotients (R₀ : Subalgebra vk.integer K) (T : Set K) (j : K) : R₀ ≤ adjoinQuotients R₀ T j := fun _ h =>
  Algebra.subset_adjoin (Or.inl h)

theorem div_mem_adjoinQuotients {R₀ : Subalgebra vk.integer K} {T : Set K} {j t : K} (ht : t ∈ T) : t / j ∈ adjoinQuotients R₀ T j :=
  Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩)

theorem hasCoeffsIn_mul {σ : Type} {S : Subalgebra vk.integer K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) : HasCoeffsIn (S : Set K) (F * G) := by
  classical
  intro d
  rw [MvPowerSeries.coeff_mul]
  exact S.sum_mem fun p _ => S.mul_mem (hF _) (hG _)

theorem hasCoeffsIn_pow {σ : Type} {S : Subalgebra vk.integer K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F) (n : ℕ) :
    HasCoeffsIn (S : Set K) (F ^ n) := by
  induction n with
  | zero =>
    classical
    intro d
    rw [pow_zero, MvPowerSeries.coeff_one]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul ih hF

theorem hasCoeffsIn_mono {σ : Type} {S S' : Subalgebra vk.integer K} (h : S ≤ S') {F : MvPowerSeries σ K}
    (hF : HasCoeffsIn (S : Set K) F) : HasCoeffsIn (S' : Set K) F := fun d => h (hF d)

theorem mvPowerSeries_C_ne_zero {σ : Type} {a : K} (ha : a ≠ 0) : (MvPowerSeries.C (σ := σ) a : MvPowerSeries σ K) ≠ 0 := by
  intro h
  apply ha
  have := congrArg MvPowerSeries.constantCoeff h
  simpa using this

theorem exists_unit_mul_C_and_hasCoeffsIn_adjoinQuotients (hSA : CoeffSpanProperties vk) (hK : CoeffPreservationProperties vk) {σ : Type} (τ : PowerSeriesHom vk K σ) {R₀ : Subalgebra vk.integer K} {T : Set K} {j : K}
    (hj : j ∈ T) (hj0 : j ≠ 0) (hR₀ : MapsCoeffsInto τ (R₀ : Set K)) (hT : MapsCoeffsInto τ (span R₀ T)) (hmove : IsDeformationMap τ) :
    ∃ U : MvPowerSeries σ K, HasCoeffsIn (adjoinQuotients R₀ T j : Set K) U ∧ HasCoeffsIn (adjoinQuotients R₀ T j : Set K) U⁻¹ ∧ U * U⁻¹ = 1 ∧
      τ j = U * C j ∧ ∀ f ∈ adjoinQuotients R₀ T j, HasCoeffsIn (adjoinQuotients R₀ T j : Set K) (τ f) := by
  set B := adjoinQuotients R₀ T j with hBdef
  have hdiv : ∀ t ∈ span R₀ T, HasCoeffsIn (B : Set K) (τ t * C j⁻¹) := by
    intro t ht d
    rw [MvPowerSeries.coeff_mul_C, ← div_eq_mul_inv]
    exact div_mem_adjoin_div_of_mem_span j (hT t ht d)
  set U := τ j * C j⁻¹ with hU
  have hUc : HasCoeffsIn (B : Set K) U := hdiv j (subset_span hj)
  have hU0 : MvPowerSeries.constantCoeff U = 1 := by
    rw [hU, map_mul, hmove j, MvPowerSeries.constantCoeff_C, mul_inv_cancel₀ hj0]
  obtain ⟨hUi, hUU⟩ := hSA.coefIn_inv (R := B) hUc (by rw [hU0]; exact isUnitIn_one B)
  have hτj : τ j = U * C j := by
    rw [hU, mul_assoc, ← map_mul, inv_mul_cancel₀ hj0, map_one, mul_one]
  have hτinv : τ j⁻¹ = C j⁻¹ * U⁻¹ := by
    have h1 : τ j⁻¹ * τ j = 1 := by rw [← map_mul, inv_mul_cancel₀ hj0, map_one]
    calc τ j⁻¹ = τ j⁻¹ * (τ j * (C j⁻¹ * U⁻¹)) := by
          rw [hτj]
          have : U * C j * (C j⁻¹ * U⁻¹) = (U * U⁻¹) * C (j * j⁻¹) := by rw [map_mul]; ring
          rw [this, hUU, mul_inv_cancel₀ hj0, map_one, mul_one, mul_one]
      _ = C j⁻¹ * U⁻¹ := by rw [← mul_assoc, h1, one_mul]
  refine ⟨U, hUc, hUi, hUU, hτj, ?_⟩
  apply hK.kadjoin τ
  rintro f (hf | ⟨t, ht, rfl⟩)
  · exact hasCoeffsIn_mono (le_adjoinQuotients R₀ T j) (hR₀ f hf)
  · show HasCoeffsIn (B : Set K) (τ (t / j))
    rw [div_eq_mul_inv, map_mul, hτinv, ← mul_assoc]
    exact hasCoeffsIn_mul (hdiv t (subset_span ht)) hUi

theorem hasCoeffsIn_of_mem_normalizedBlowupChart (hSA : CoeffSpanProperties vk) (hK : CoeffPreservationProperties vk) {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) {R₀ z : Subalgebra vk.integer K}
    {T : Set K} {j : K} (hj : j ∈ T) (hj0 : j ≠ 0) (hjR : j ∈ R₀) (hR₀ : MapsCoeffsInto τ (R₀ : Set K))
    (hT : MapsCoeffsInto τ (span R₀ T)) (hmove : IsDeformationMap τ)
    (hzA : ∃ A : Subalgebra vk.integer K, A.FG ∧ IsFractionSubalgebra A ∧ IsLocalizationOf A z) (hzn : IsNormal z)
    (hBz : adjoinQuotients R₀ T j ≤ z) (haway : ∀ g ∈ normalizedBlowupChart R₀ T j, ∃ m : ℕ, j ^ m * g ∈ R₀) :
    ∀ g ∈ normalizedBlowupChart R₀ T j, HasCoeffsIn (z : Set K) (τ g) := by
  obtain ⟨U, hUc, hUi, hUU, hτj, hB⟩ := exists_unit_mul_C_and_hasCoeffsIn_adjoinQuotients hSA hK τ hj hj0 hR₀ hT hmove
  intro g hg
  have hint : IsIntegral (adjoinQuotients R₀ T j) g := isIntegral_of_mem_normalization hg
  obtain ⟨M, hM⟩ := exists_pow_mul_pow_mem_of_isIntegral (le_adjoinQuotients R₀ T j) hint
    (fun n => haway _ (Subalgebra.pow_mem _ hg n)) hjR
  refine hK.cic hzA hzn (D := C (j ^ M)) (mvPowerSeries_C_ne_zero (pow_ne_zero M hj0)) fun n => ?_
  have heq : C (j ^ M) * τ g ^ n = U⁻¹ ^ M * τ (j ^ M * g ^ n) := by
    simp only [map_mul, map_pow]
    rw [hτj]
    have : U⁻¹ ^ M * ((U * C j) ^ M * τ g ^ n) = (U * U⁻¹) ^ M * (C j ^ M * τ g ^ n) := by ring
    rw [this, hUU, one_pow, one_mul]
  rw [heq]
  exact hasCoeffsIn_mono hBz (hasCoeffsIn_mul (hasCoeffsIn_pow hUi M) (hB _ (hM n)))

theorem mapsCoeffsInto_of_isLocalizationOf (hSA : CoeffSpanProperties vk) {σ : Type} (τ : PowerSeriesHom vk K σ) {s z : Subalgebra vk.integer K} (hmove : IsDeformationMap τ)
    (hsz : IsLocalizationOf s z) (hs : ∀ g ∈ s, HasCoeffsIn (z : Set K) (τ g)) : MapsCoeffsInto τ (z : Set K) := by
  intro f hf
  obtain ⟨a, ha, c, hc, hcu, rfl⟩ := hsz.2 f hf
  have hτc : HasCoeffsIn (z : Set K) (τ c) := hs c hc
  obtain ⟨hi, hii⟩ := hSA.coefIn_inv (R := z) hτc (by rw [hmove c]; exact hcu)
  have : τ (a / c) = τ a * (τ c)⁻¹ := by
    calc τ (a / c) = τ (a / c) * (τ c * (τ c)⁻¹) := by rw [hii, mul_one]
      _ = τ (a / c * c) * (τ c)⁻¹ := by rw [map_mul, mul_assoc]
      _ = τ a * (τ c)⁻¹ := by rw [div_mul_cancel₀ _ hcu.2.1]
  rw [this]
  exact hasCoeffsIn_mul (hs a ha) hi

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChartFromBlowup
