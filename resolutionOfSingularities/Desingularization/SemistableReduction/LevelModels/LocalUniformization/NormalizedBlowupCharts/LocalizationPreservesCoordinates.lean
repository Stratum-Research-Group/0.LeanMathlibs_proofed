import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.FramedSemistableRingOfCell
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoordinateTranslationDataExists
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem scalesByUnit_mono {K : Type u} [Field K] [Algebra k K] {σ : Type} {S T : Set K} {τ : K → MvPowerSeries σ K} {m : K}
    (hST : S ⊆ T) (h : ScalesByUnit S τ m) : ScalesByUnit T τ m := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  exact ⟨u, fun d => hST (hu d), hu1, hτ⟩

theorem preservesCoordinates_of_isLocalizationOf {K : Type u} [Field K] [Algebra k K] (hKeep : CoeffPreservationProperties vk) {η : SeminormPoint vk K} (σ : FramedSemistableRing η) {τs : Type}
    (τ : PowerSeriesHom vk K τs) (hmove : IsDeformationMap τ) (E : Subalgebra vk.integer K) (hloc : IsLocalizationOf E σ.R) (hkE : MapsCoeffsInto τ E)
    (hsc : ∀ i, ScalesByUnit (σ.R : Set K) τ (σ.x i)) (hsc' : ∀ j, ScalesByUnit (σ.R : Set K) τ (σ.x' j)) : σ.PreservesCoordinates τ :=
  ⟨hKeep.kloc τ hmove hkE hloc, hsc, hsc'⟩

theorem scalesByUnit_of_dvd_pow {K : Type u} [Field K] [Algebra k K] (hKeep : CoeffPreservationProperties vk) {η : SeminormPoint vk K} (σ : FramedSemistableRing η) {τs : Type} [Finite τs]
    (τ : PowerSeriesHom vk K τs) (hmove : IsDeformationMap τ) (hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (hk : MapsCoeffsInto τ σ.R) {p₀ m : K} (hp0 : p₀ ≠ 0)
    (hsc : ScalesByUnit ((⊥ : Subalgebra vk.integer K) : Set K) τ p₀) (hm : m ∈ σ.R) (hm0 : m ≠ 0)
    (hdiv : ∃ n : ℕ, p₀ ^ n / m ∈ σ.R) : ScalesByUnit (σ.R : Set K) τ m := by
  have hpow : ∀ n : ℕ, ScalesByUnit (σ.R : Set K) τ (p₀ ^ n) := by
    intro n
    induction n with
    | zero => exact ⟨1, hasCoeffsIn_one σ.R, by simp, by simp⟩
    | succ n ih => rw [pow_succ]; exact scalesByUnit_mul ih (scalesByUnit_of_scalesByUnit_bot hsc)
  obtain ⟨n, hn⟩ := hdiv
  have e : m * (p₀ ^ n / m) = p₀ ^ n := by rw [mul_comm, div_mul_cancel₀ _ hm0]
  refine hKeep.kmono τ hmove hlev σ.pt hk hm hn ?_ ?_
  · rw [e]; exact pow_ne_zero _ hp0
  · rw [e]; exact hpow n

theorem isUnitIn_mul {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) :
    IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_prod {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {β : Type} (s : Finset β) (f : β → K)
    (h : ∀ b ∈ s, IsUnitIn R (f b)) : IsUnitIn R (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsUnitIn, R.one_mem]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoordinateTranslationDataExists
