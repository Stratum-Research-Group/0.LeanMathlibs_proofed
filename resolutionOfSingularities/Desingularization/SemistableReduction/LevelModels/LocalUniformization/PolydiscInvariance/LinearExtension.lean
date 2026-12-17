import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.UniquenessOfDeformationMaps
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem radiusPow_one (d : σ →₀ ℕ) : radiusPow (fun _ : σ => (1 : ℝ)) d = 1 := by simp [radiusPow]

theorem sum_mem_support_and_toFun_sum_le (w : SeminormPoint vk K) {ι : Type*} (s : Finset ι) (f : ι → K) {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ i ∈ s, f i ∈ w.R ∧ w.v (f i) ≤ t) : (∑ i ∈ s, f i) ∈ w.R ∧ w.v (∑ i ∈ s, f i) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toFun_zero, ht]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact ⟨w.R.add_mem h1.1 h2.1, le_trans (w.add _ h1.1 _ h2.1) (max_le h1.2 h2.2)⟩

theorem isInvariantUnderUnitPolydisc_const (w : SeminormPoint vk K) : IsInvariantUnderUnitPolydisc w (const vk σ : K → MvPowerSeries σ K) := by
  classical
  intro f hf
  refine ⟨fun d => ?_, fun d => ?_⟩
  · rw [const_apply, coeff_C]; split_ifs
    · exact hf
    · exact w.R.zero_mem
  · rw [const_apply, coeff_C, radiusPow_one, mul_one]; split_ifs
    · exact le_rfl
    · rw [toFun_zero]; exact w.nonneg f

theorem mem_bot_iff {x : K} : x ∈ (⊥ : Subalgebra vk.integer K) ↔ ∃ c : k, vk c ≤ 1 ∧ algebraMap k K c = x := by
  rw [Algebra.mem_bot]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, c.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, hc⟩, rfl⟩

theorem apply_eq_C_of_mem_bot (τ : PowerSeriesHom vk K σ) {x : K} (hx : x ∈ (⊥ : Subalgebra vk.integer K)) : τ x = C x := by
  obtain ⟨c, -, rfl⟩ := mem_bot_iff.1 hx
  rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]

theorem coeff_linearExtension (τ : K → MvPowerSeries σ K) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    ∃ s : Finset ((σ →₀ ℕ) × (σ →₀ ℕ)), (∀ e, e ∈ s ↔ e.1 + e.2 = d) ∧
      coeff d (linearExtension τ F) = ∑ e ∈ s, coeff e.1 (τ (coeff e.2 F)) := by
  classical
  exact ⟨Finset.HasAntidiagonal.antidiagonal d, fun e => Finset.HasAntidiagonal.mem_antidiagonal, by unfold linearExtension; rfl⟩

theorem linearExtension_eq_self_of_hasCoeffsIn_bot (τ : PowerSeriesHom vk K σ) (u : MvPowerSeries σ K) (hu : HasCoeffsIn ((⊥ : Subalgebra vk.integer K) : Set K) u) :
    linearExtension τ u = u := by
  classical
  ext d
  obtain ⟨s, hs, he⟩ := coeff_linearExtension τ u d
  rw [he, Finset.sum_eq_single ((0 : σ →₀ ℕ), d)]
  · rw [apply_eq_C_of_mem_bot τ (hu _), coeff_zero_C]
  · intro e he1 hne
    have h1 : e.1 ≠ 0 := by
      intro h0; apply hne
      have := (hs e).1 he1
      rw [h0, zero_add] at this
      exact Prod.ext h0 this
    rw [apply_eq_C_of_mem_bot τ (hu _), coeff_C, if_neg h1]
  · intro h; exact absurd ((hs _).2 (zero_add d)) h

theorem isBoundedOnPolydisc_linearExtension (w : SeminormPoint vk K) {τ : PowerSeriesHom vk K σ} (hτ : IsInvariantUnderUnitPolydisc w τ) {F : MvPowerSeries σ K} {t : ℝ} (ht : 0 ≤ t)
    (hF : IsBoundedOnPolydisc w (fun _ => 1) F t) : IsBoundedOnPolydisc w (fun _ => 1) (linearExtension τ F) t := by
  have key : ∀ d, coeff d (linearExtension τ F) ∈ w.R ∧ w.v (coeff d (linearExtension τ F)) ≤ t := by
    intro d
    obtain ⟨s, -, he⟩ := coeff_linearExtension τ F d
    rw [he]
    refine sum_mem_support_and_toFun_sum_le w s _ ht fun e _ => ?_
    have hg := hF.1 e.2
    have hgv : w.v (coeff e.2 F) ≤ t := by have := hF.2 e.2; rwa [radiusPow_one, mul_one] at this
    have h2 := hτ (coeff e.2 F) hg
    have h3 := h2.2 e.1
    rw [radiusPow_one, mul_one] at h3
    exact ⟨h2.1 e.1, le_trans h3 hgv⟩
  exact ⟨fun d => (key d).1, fun d => by rw [radiusPow_one, mul_one]; exact (key d).2⟩

theorem hasCoeffsIn_bot_sub_one {u : MvPowerSeries σ K} (hu : HasCoeffsIn ((⊥ : Subalgebra vk.integer K) : Set K) u) :
    HasCoeffsIn ((⊥ : Subalgebra vk.integer K) : Set K) (u - 1) := by
  classical
  intro d
  rw [map_sub, coeff_one]
  refine Subalgebra.sub_mem _ (hu d) ?_
  split_ifs
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing
