import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MultiplicativeGroupLaw
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationUnitNorm
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}

theorem C_mem_polynomialSubalgebra {σ : Type} {S : Subalgebra vk.integer K'} {x : K'} (hx : x ∈ S) : (C x : MvPowerSeries σ K') ∈ polynomialSubalgebra S σ :=
  Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)

theorem X_mem_polynomialSubalgebra {σ : Type} (S : Subalgebra vk.integer K') (j : σ) : (X j : MvPowerSeries σ K') ∈ polynomialSubalgebra S σ :=
  Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)

theorem isInHenselization_of_mem_polynomialSubalgebra {σ : Type} (τ : K' → MvPowerSeries σ K') (R S : Subalgebra vk.integer K') (hSR : S ≤ R)
    (hp : ∀ f ∈ S, τ f ∈ polynomialSubalgebra S σ) (hlev : ∃ K₀ : Subfield K', IsFieldOfDefinition vk K₀) : IsInHenselization R S τ := by
  classical
  have hU1 : HasUnitCoeff R (1 : MvPowerSeries σ K') := ⟨0, by
    rw [coeff_zero_eq_constantCoeff_apply, map_one]
    exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩⟩
  refine ⟨hSR, fun f hf => (polynomialSubalgebra_le_mvPowerSeriesCoeffsIn S) (hp f hf), 0, 0, 1, Polynomial.X, fun d => by
    rw [map_zero]; exact S.zero_mem, Polynomial.monic_X, fun n => ?_, by simp, ?_,
    Subalgebra.zero_mem _, Subalgebra.one_mem _, hU1, fun d => ?_, fun f hf =>
    ⟨τ f, le_sup_left (a := polynomialSubalgebra S σ) (hp f hf), 1, Subalgebra.one_mem _, hU1, one_mul _⟩,
    hlev.imp fun K₀ hK₀ => ⟨hK₀, fun d => by rw [map_zero]; exact K₀.zero_mem⟩⟩
  · rw [Polynomial.coeff_X]; split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  · rw [Polynomial.derivative_X, Polynomial.eval_one]; exact hU1
  · rw [mul_zero, sub_zero, map_zero]
    exact ⟨R.zero_mem, fun h => h.2.1 rfl⟩

variable {i : K →ₐ[k] K'} {v : Fin s → K'} {b : Fin s} {τ' : PowerSeriesHom vk K' Unit}

section
variable (hi : ∀ f, τ' (i f) = C (i f))
  (hv : ∀ b', τ' (v b') = if b' = b then C (v b') * (1 + X ()) else C (v b'))
include hi hv

theorem compRenameFinOne_mem_polynomialSubalgebra_adjoin (S₀ : Subalgebra vk.integer K) :
    ∀ f ∈ Algebra.adjoin vk.integer (i '' (S₀ : Set K) ∪ Set.range v),
      compRenameFinOne τ' f ∈ polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (S₀ : Set K) ∪ Set.range v)) (Fin 1) := by
  set S' := Algebra.adjoin vk.integer (i '' (S₀ : Set K) ∪ Set.range v)
  have : S' ≤ (polynomialSubalgebra S' (Fin 1)).comap ((compRenameFinOne τ').restrictScalars vk.integer) := by
    rw [Algebra.adjoin_le_iff]
    rintro _ (⟨f, hf, rfl⟩ | ⟨b', rfl⟩)
    · change compRenameFinOne τ' (i f) ∈ polynomialSubalgebra S' (Fin 1)
      rw [compRenameFinOne_map_eq_C hi hv]
      exact C_mem_polynomialSubalgebra (Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩))
    · change compRenameFinOne τ' (v b') ∈ polynomialSubalgebra S' (Fin 1)
      have hvS : v b' ∈ S' := Algebra.subset_adjoin (Or.inr ⟨b', rfl⟩)
      rw [compRenameFinOne_apply_var hi hv]
      split_ifs
      · exact Subalgebra.mul_mem _ (C_mem_polynomialSubalgebra hvS)
          (Subalgebra.add_mem _ (Subalgebra.one_mem _) (X_mem_polynomialSubalgebra _ _))
      · exact C_mem_polynomialSubalgebra hvS
  exact fun f hf => this hf

theorem compRenameFinOne_var_mem_polynomialSubalgebra_top (b' : Fin s) : compRenameFinOne τ' (v b') ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K') (Fin 1) := by
  rw [compRenameFinOne_apply_var hi hv]
  split_ifs
  · exact Subalgebra.mul_mem _ (C_mem_polynomialSubalgebra trivial)
      (Subalgebra.add_mem _ (Subalgebra.one_mem _) (X_mem_polynomialSubalgebra _ _))
  · exact C_mem_polynomialSubalgebra trivial

end

theorem mem_boundedAlgebraicSeries_of_bounded_of_mul_eq {η' : SeminormPoint vk K'} {F : MvPowerSeries (Fin 1) K'} (hb : ∃ t, IsBoundedOnPolydisc η' (fun _ => 1) F t)
    (hq : ∃ a ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K') (Fin 1), ∃ b ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K') (Fin 1), b ≠ 0 ∧ b * F = a) :
    F ∈ boundedAlgebraicSeries η' (Fin 1) := by
  classical
  obtain ⟨a, ha, b, hb', hb0, hab⟩ := hq
  refine ⟨hb, Polynomial.C b * Polynomial.X - Polynomial.C a, fun h => ?_, fun n => ?_, ?_⟩
  · have := congrArg (fun G => Polynomial.coeff G 1) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C, one_ne_zero, if_false, sub_zero, Polynomial.coeff_zero] at this
    exact hb0 this
  · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    refine Subalgebra.sub_mem _ (Subalgebra.mul_mem _ hb' ?_) ?_
    · split_ifs
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
    · split_ifs
      · exact ha
      · exact Subalgebra.zero_mem _
  · simp [hab]

theorem isBoundedOnPolydisc_C {η' : SeminormPoint vk K'} (hR' : η'.R = ⊤) (x : K') : IsBoundedOnPolydisc η' (fun _ => 1) (C x : MvPowerSeries (Fin 1) K') (η'.v x) := by
  classical
  refine ⟨fun d => by rw [hR']; trivial, fun d => ?_⟩
  have hrp : radiusPow (fun _ : Fin 1 => (1 : ℝ)) d = 1 := by simp [radiusPow]
  rw [hrp, mul_one, coeff_C]
  split_ifs
  · exact le_rfl
  · rw [toFun_zero hR']; exact η'.nonneg x

theorem isBoundedOnPolydisc_X {η' : SeminormPoint vk K'} (hR' : η'.R = ⊤) : IsBoundedOnPolydisc η' (fun _ => 1) (X 0 : MvPowerSeries (Fin 1) K') 1 := by
  classical
  refine ⟨fun d => by rw [hR']; trivial, fun d => ?_⟩
  have hrp : radiusPow (fun _ : Fin 1 => (1 : ℝ)) d = 1 := by simp [radiusPow]
  rw [hrp, mul_one, coeff_X]
  split_ifs
  · rw [η'.one]
  · rw [toFun_zero hR']; exact zero_le_one

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationUnitNorm
