import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.NormalizationIntegrality
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BallGroupLaw
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by simp⟩

theorem isUnitIn_inv {R : Subalgebra vk.integer K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem isUnitIn_pow {R : Subalgebra vk.integer K} {x : K} (hx : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih hx

theorem isUnitIn_zpow {R : Subalgebra vk.integer K} {x : K} (hx : IsUnitIn R x) (n : ℤ) : IsUnitIn R (x ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact isUnitIn_pow hx m
  · rw [zpow_neg, zpow_natCast]; exact isUnitIn_inv (isUnitIn_pow hx m)

theorem isUnitIn_prod {R : Subalgebra vk.integer K} {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) :=
  Finset.prod_induction _ (IsUnitIn R) (fun _ _ => isUnitIn_mul) (isUnitIn_one R) h

theorem span_subset {R : Subalgebra vk.integer K} {S : Set K} (h : S ⊆ R) : span R S ⊆ R := by
  intro z hz
  change z ∈ Submodule.span R S at hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 hx

theorem toFun_eq_zero_of_mem_span (w : SeminormPoint vk K) {R : Subalgebra vk.integer K} (hR : R ≤ w.R) {S : Set K}
    (hS : ∀ s ∈ S, s ∈ w.R ∧ w.v s = 0) : ∀ z ∈ span R S, z ∈ w.R ∧ w.v z = 0 := by
  intro z hz
  change z ∈ Submodule.span R S at hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => exact ⟨w.R.zero_mem, PushedValuationInvariant.toFun_zero w⟩
  | add x y _ _ hx hy =>
    refine ⟨w.R.add_mem hx.1 hy.1, le_antisymm ?_ (w.nonneg _)⟩
    calc w.v (x + y) ≤ max (w.v x) (w.v y) := w.add x hx.1 y hy.1
      _ = 0 := by rw [hx.2, hy.2, max_self]
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact ⟨w.R.mul_mem (hR r.2) hx.1, by rw [w.mul _ (hR r.2) _ hx.1, hx.2, mul_zero]⟩

theorem radiusPow_pos {σ : Type} {r : ℝ} (hr : 0 < r) (d : σ →₀ ℕ) : 0 < radiusPow (fun _ => r) d := by
  unfold radiusPow Finsupp.prod; exact Finset.prod_pos fun i _ => pow_pos hr _

theorem hasCoeffsIn_add {σ : Type} {S : Subalgebra vk.integer K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) : HasCoeffsIn (S : Set K) (F + G) := fun d => by
  rw [map_add]; exact S.add_mem (hF d) (hG d)

theorem hasCoeffsIn_X {σ : Type} (S : Subalgebra vk.integer K) (j : σ) : HasCoeffsIn (S : Set K) (X j : MvPowerSeries σ K) := by
  classical
  intro d; rw [coeff_X]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem hasCoeffsInWithoutConstant_ballGroupLaw {σ : Type} (S : Subalgebra vk.integer K) (ε : σ → Bool) : HasCoeffsInWithoutConstant (S : Set K) (PushedValuationInvariant.ballGroupLaw (K := K) ε) := by
  intro i
  refine ⟨?_, PushedValuationInvariant.constantCoeff_ballGroupLaw ε i⟩
  unfold PushedValuationInvariant.ballGroupLaw
  refine hasCoeffsIn_add (hasCoeffsIn_add (hasCoeffsIn_X S _) (hasCoeffsIn_X S _)) ?_
  split_ifs
  · exact coefIn_mul (hasCoeffsIn_X S _) (hasCoeffsIn_X S _)
  · intro d; rw [map_zero]; exact S.zero_mem

theorem preservesCoordinates_ball (hRS : SemistableChartLogCoordinates vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) {η : SeminormPoint vk K} (Cr : FramedSemistableRing η) (q : PowerSeriesHom vk K Cr.CoordIndex)
    (hb : IsTranslationBall vk q Cr.coord Cr.isMultiplicative) : Cr.PreservesCoordinates q := by
  obtain ⟨⟨q0, hq0b, hq0k⟩, -, -⟩ := hRS.ball Cr
  have : q = q0 := hPowerSeriesExtension.uniq Cr.coord q q0 hb.2.1 (fun f => by rw [hb.1 f, hq0b.1 f])
    (fun i => by rw [hb.2.2.2.1 i, hq0b.2.2.2.1 i])
  subst this; exact hq0k

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
