import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RenameCoeffsIn
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.NonunitNormBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoeffSubalgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

section
variable {η : SeminormPoint vk K}

theorem gaussNorm_le_of_forall_le {F : MvPowerSeries σ K} {t : ℝ} (h : ∀ d, η.v (coeff d F) ≤ t) : gaussNorm η F ≤ t :=
  ciSup_le h

theorem apply_coeff_le_gaussNorm {F : MvPowerSeries σ K} {t : ℝ} (h : ∀ d, η.v (coeff d F) ≤ t) (d : σ →₀ ℕ) :
    η.v (coeff d F) ≤ gaussNorm η F :=
  le_ciSup (f := fun d => η.v (coeff d F)) ⟨t, by rintro _ ⟨d, rfl⟩; exact h d⟩ d

theorem eq_zero_of_gaussNorm_eq_zero (hR : η.R = ⊤) {F : MvPowerSeries σ K} {t : ℝ} (h : ∀ d, η.v (coeff d F) ≤ t)
    (h0 : gaussNorm η F = 0) : F = 0 := by
  ext d
  rw [show coeff d (0 : MvPowerSeries σ K) = 0 from map_zero _]
  exact eq_zero_of_toFun_eq_zero hR (le_antisymm ((apply_coeff_le_gaussNorm h d).trans h0.le) (η.nonneg _))

theorem gaussNorm_le_one_of_hasCoeffsIn {R : Subalgebra vk.integer K} (hc : η.HasCenter R) {F : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F) :
    gaussNorm η F ≤ 1 :=
  gaussNorm_le_of_forall_le fun d => (hc.2 _ (hF d)).1

theorem gaussNorm_eq_one_of_hasUnitCoeff {R : Subalgebra vk.integer K} (hc : η.HasCenter R) {F : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hU : HasUnitCoeff R F) : gaussNorm η F = 1 := by
  refine le_antisymm (gaussNorm_le_one_of_hasCoeffsIn hc hF) ?_
  obtain ⟨d, hd⟩ := hU
  have h1 : η.v (coeff d F) = 1 := by
    rcases (hc.2 _ (hF d)).1.lt_or_eq with h | h
    · exact absurd hd ((hc.2 _ (hF d)).2.1 h)
    · exact h
  rw [← h1]
  exact apply_coeff_le_gaussNorm (fun d => (hc.2 _ (hF d)).1) d

theorem hasUnitCoeff_of_gaussNorm_eq_one {R : Subalgebra vk.integer K} (hM : NonunitsBoundedAwayFromOne η R) {F : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hL : HasCoeffsInFieldOfDefinition vk F) (h : gaussNorm η F = 1) : HasUnitCoeff R F := by
  by_contra hn
  obtain ⟨K₀, hK₀, hFK⟩ := hL
  obtain ⟨c, hc1, hcb⟩ := hM K₀ hK₀
  have : gaussNorm η F ≤ c := gaussNorm_le_of_forall_le fun d => hcb _ ⟨hF d, fun hu => hn ⟨d, hu⟩⟩ (hFK d)
  linarith

theorem nonunitsBoundedAwayFromOne_ring (hML : NormBoundOfNonunitsAtLocalization vk) (C : FramedSemistableRing η) : NonunitsBoundedAwayFromOne η C.R := by
  obtain ⟨A, hA, p, hp, hRp⟩ := C.pt
  have hc := C.cen
  rw [hRp] at hc ⊢
  exact hML η A p hA.1 hp hc

end

section
variable {R : Subalgebra vk.integer K}

theorem exists_mul_eq_one_of_constantCoeff_eq_one {F : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F) (h1 : constantCoeff F = 1) :
    ∃ F', HasCoeffsIn (R : Set K) F' ∧ F * F' = 1 := by
  let F₀ : MvPowerSeries σ R := fun d => ⟨coeff d F, hF d⟩
  have hmap : MvPowerSeries.map R.val.toRingHom F₀ = F := by
    ext d; rw [coeff_map]; rfl
  have hc : constantCoeff F₀ = ((1 : Rˣ) : R) := by
    apply Subtype.ext
    rw [Units.val_one, OneMemClass.coe_one, ← h1, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply]
    rfl
  refine ⟨MvPowerSeries.map R.val.toRingHom (invOfUnit F₀ 1), fun d => ?_, ?_⟩
  · rw [coeff_map]; exact (coeff d (invOfUnit F₀ 1)).2
  · rw [← hmap, ← map_mul, mul_invOfUnit F₀ 1 hc, map_one]

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoeffSubalgebra
