import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightedPowerSumCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

theorem isUnitIn_mul {R : Subalgebra vk.integer K'} {a b : K'} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) := by
  refine ⟨Subalgebra.mul_mem _ ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, ?_⟩
  rw [mul_inv]
  exact Subalgebra.mul_mem _ ha.2.2 hb.2.2

def quotientByConstUnitSubalgebra (R' : Subalgebra vk.integer K') (Bc : Subalgebra vk.integer (MvPowerSeries σ K')) : Subalgebra vk.integer (MvPowerSeries σ K') where
  carrier := {F | ∃ P₁ ∈ Bc, ∃ P₂ ∈ Bc, IsUnitIn R' (constantCoeff P₂) ∧ P₂ * F = P₁}
  mul_mem' := by
    rintro F G ⟨P₁, h1, P₂, h2, hu, he⟩ ⟨Q₁, k1, Q₂, k2, ku, ke⟩
    refine ⟨P₁ * Q₁, Subalgebra.mul_mem _ h1 k1, P₂ * Q₂, Subalgebra.mul_mem _ h2 k2, ?_, ?_⟩
    · rw [map_mul]; exact isUnitIn_mul hu ku
    · rw [← he, ← ke]; ring
  add_mem' := by
    rintro F G ⟨P₁, h1, P₂, h2, hu, he⟩ ⟨Q₁, k1, Q₂, k2, ku, ke⟩
    refine ⟨P₁ * Q₂ + Q₁ * P₂, Subalgebra.add_mem _ (Subalgebra.mul_mem _ h1 k2) (Subalgebra.mul_mem _ k1 h2),
      P₂ * Q₂, Subalgebra.mul_mem _ h2 k2, ?_, ?_⟩
    · rw [map_mul]; exact isUnitIn_mul hu ku
    · rw [← he, ← ke]; ring
  algebraMap_mem' := fun c => ⟨_, Subalgebra.algebraMap_mem Bc c, 1, Subalgebra.one_mem _,
    by rw [map_one]; exact isUnitIn_one R', one_mul _⟩

theorem le_quotientByConstUnitSubalgebra (R' : Subalgebra vk.integer K') (Bc : Subalgebra vk.integer (MvPowerSeries σ K')) : Bc ≤ quotientByConstUnitSubalgebra R' Bc := by
  intro F hF
  refine ⟨F, hF, 1, Subalgebra.one_mem _, ?_, one_mul _⟩
  rw [map_one]
  exact isUnitIn_one R'

theorem inv_mem_quotientByConstUnitSubalgebra {R' : Subalgebra vk.integer K'} {Bc : Subalgebra vk.integer (MvPowerSeries σ K')} {F : MvPowerSeries σ K'}
    (hF : F ∈ quotientByConstUnitSubalgebra R' Bc) (hu : IsUnitIn R' (constantCoeff F)) : F⁻¹ ∈ quotientByConstUnitSubalgebra R' Bc ∧ F * F⁻¹ = 1 := by
  obtain ⟨P₁, h1, P₂, h2, hu2, he⟩ := hF
  have hFF : F * F⁻¹ = 1 := MvPowerSeries.mul_inv_cancel F hu.2.1
  refine ⟨⟨P₂, h2, P₁, h1, ?_, ?_⟩, hFF⟩
  · rw [← he, map_mul]; exact isUnitIn_mul hu2 hu
  · rw [← he, mul_assoc, hFF, mul_one]

namespace RescaledExtensionHypotheses
variable {q : PowerSeriesHom vk K σ} {Sg : Set K} {θ : K} {g : Polynomial K} {h h' : K} {s : Finset K}
  {m N : ℕ} {i : K →ₐ[k] K'} {v : K'} {ψ : PowerSeriesHom vk K' σ} (Cx : RescaledExtensionHypotheses q Sg θ g h h' s m N i v ψ)
include Cx

theorem scale_mul_mul_inv_pow_eq (m' : ℕ) (hm' : m' ≤ N - 1) :
    (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g)) * ((i h)⁻¹) ^ m'
      = (v / i h ^ N) * i (h ^ (N - 1 - m') * h') := by
  have k1 : h ^ (N - 2) * h' ^ 2 * Polynomial.eval θ (Polynomial.derivative g)
      = h ^ (N - 1 - m') * h' * h ^ m' := by
    have e2 : h ^ (N - 1) = h ^ (N - 2) * h := by rw [← pow_succ]; congr 1; have := Cx.hN; omega
    have e3 : h ^ (N - 1) = h ^ (N - 1 - m') * h ^ m' := by rw [← pow_add]; congr 1; omega
    calc h ^ (N - 2) * h' ^ 2 * Polynomial.eval θ (Polynomial.derivative g)
          = h ^ (N - 2) * (h' * Polynomial.eval θ (Polynomial.derivative g)) * h' := by ring
      _ = h ^ (N - 2) * h * h' := by rw [← Cx.D.hh]
      _ = h ^ (N - 1) * h' := by rw [e2]
      _ = h ^ (N - 1 - m') * h' * h ^ m' := by rw [e3]; ring
  have k2 : (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g))
      = (v / i h ^ N) * i (h ^ (N - 1 - m') * h') * (i h) ^ m' := by
    rw [show (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g))
        = (v / i h ^ N) * i (h ^ (N - 2) * h' ^ 2 * Polynomial.eval θ (Polynomial.derivative g)) by
      rw [map_mul i (h ^ (N - 2) * h' ^ 2) (Polynomial.eval θ (Polynomial.derivative g))]; ring,
      k1, map_mul i _ (h ^ m'), map_pow i h m', mul_assoc]
  rw [k2, mul_assoc, ← mul_pow, mul_inv_cancel₀ Cx.map_h_ne_zero, one_pow, mul_one]

theorem mem_adjoinedSubalgebra_of_mem_polynomialSubalgebra {F : MvPowerSeries σ K'}
    (hF : F ∈ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ) :
    F ∈ (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ ⊔
      Algebra.adjoin vk.integer {(weightedPowerSum (RescaledExtensionHypotheses.clearedCoeff Cx) (scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
        (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))))
        (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree)}) :=
  le_sup_left (a := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ) hF

theorem root_mem_adjoinedSubalgebra : weightedPowerSum (RescaledExtensionHypotheses.clearedCoeff Cx) (scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
        (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))))
        (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree ∈
    (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ ⊔
      Algebra.adjoin vk.integer {(weightedPowerSum (RescaledExtensionHypotheses.clearedCoeff Cx) (scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
        (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))))
        (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree)}) :=
  le_sup_right (b := Algebra.adjoin vk.integer {(weightedPowerSum (RescaledExtensionHypotheses.clearedCoeff Cx) (scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
        (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))))
        (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree)})
    (Algebra.subset_adjoin rfl)

theorem C_mem_quotientByConstUnitSubalgebra (R' : Subalgebra vk.integer K') {a : K'}
    (ha : a ∈ Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) :
    C a ∈ quotientByConstUnitSubalgebra R' (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ ⊔
      Algebra.adjoin vk.integer {(weightedPowerSum (RescaledExtensionHypotheses.clearedCoeff Cx) (scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
        (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))))
        (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree)}) :=
  le_quotientByConstUnitSubalgebra R' _ (Cx.mem_adjoinedSubalgebra_of_mem_polynomialSubalgebra (C_mem_polynomialSubalgebra ha))

theorem scaledDisplacement_mem_quotientByConstUnitSubalgebra (R' : Subalgebra vk.integer K') :
    scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))) ∈
    quotientByConstUnitSubalgebra R' (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ ⊔
      Algebra.adjoin vk.integer {(weightedPowerSum (RescaledExtensionHypotheses.clearedCoeff Cx) (scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
        (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))))
        (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree)}) := by
  refine ⟨-RescaledExtensionHypotheses.clearedCoeff Cx 0, Cx.mem_adjoinedSubalgebra_of_mem_polynomialSubalgebra (Subalgebra.neg_mem _ (Cx.clearedCoeff_mem_polynomialSubalgebra 0)), _, Cx.root_mem_adjoinedSubalgebra, ?_, ?_⟩
  · rw [Cx.constantCoeff_weightedPowerSum]; exact isUnitIn_one R'
  · rw [mul_comm, Cx.scaledDisplacement_mul_weightedPowerSum]

def constAddMulSubalgebra (R' : Subalgebra vk.integer K') : Subalgebra vk.integer K where
  carrier := {a | i a ∈ Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}) ∧
    ∃ E ∈ quotientByConstUnitSubalgebra R' (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ ⊔
      Algebra.adjoin vk.integer {(weightedPowerSum (RescaledExtensionHypotheses.clearedCoeff Cx) (scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
        (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))))
        (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree)}),
      ψ (i a) = C (i a) + C ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g))) * E}
  mul_mem' := by
    rintro a b ⟨ha, Ea, hEa, hψa⟩ ⟨hb, Eb, hEb, hψb⟩
    refine ⟨by rw [map_mul]; exact Subalgebra.mul_mem _ ha hb,
      C (i a) * Eb + Ea * C (i b) + C ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g))) * Ea * Eb, ?_, ?_⟩
    · exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Cx.C_mem_quotientByConstUnitSubalgebra R' ha) hEb)
        (Subalgebra.mul_mem _ hEa (Cx.C_mem_quotientByConstUnitSubalgebra R' hb)))
        (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Cx.C_mem_quotientByConstUnitSubalgebra R' (Subalgebra.mul_mem _ Cx.scale_mem Cx.map_derivative_eval_mem)) hEa) hEb)
    · rw [map_mul i, map_mul ψ, hψa, hψb, map_mul (C : K' →+* MvPowerSeries σ K') (i a) (i b)]
      generalize (C ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g))) : MvPowerSeries σ K') = W
      ring
  add_mem' := by
    rintro a b ⟨ha, Ea, hEa, hψa⟩ ⟨hb, Eb, hEb, hψb⟩
    refine ⟨by rw [map_add]; exact Subalgebra.add_mem _ ha hb, Ea + Eb, Subalgebra.add_mem _ hEa hEb, ?_⟩
    rw [map_add i, map_add ψ, hψa, hψb, map_add (C : K' →+* MvPowerSeries σ K') (i a) (i b)]
    generalize (C ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g))) : MvPowerSeries σ K') = W
    ring
  algebraMap_mem' := by
    intro c
    have e : algebraMap vk.integer K c = algebraMap k K (c : k) := rfl
    have e' : algebraMap k K' (c : k) = algebraMap vk.integer K' c := rfl
    refine ⟨by rw [e, AlgHom.commutes, e']; exact Subalgebra.algebraMap_mem _ c, 0, Subalgebra.zero_mem _, ?_⟩
    rw [e, AlgHom.commutes, AlgHom.commutes, mul_zero, add_zero, MvPowerSeries.algebraMap_apply]

theorem adjoin_insert_le_constAddMulSubalgebra (R' : Subalgebra vk.integer K') : Algebra.adjoin vk.integer (insert θ Sg) ≤ Cx.constAddMulSubalgebra R' := by
  apply Algebra.adjoin_le
  intro z hz
  rcases hz with hz | hz
  · rw [hz]; exact ⟨Cx.map_mem_adjoin_of_mem Cx.hθA, _, Cx.scaledDisplacement_mem_quotientByConstUnitSubalgebra R', Cx.map_eq_C_add_C_mul_scaledDisplacement⟩
  · obtain ⟨E₁, hE₁, D, hD, hD1, e⟩ := Cx.exists_mul_map_sub_C_eq_C_mul hz
    obtain ⟨hDi, hDD⟩ := inv_mem_quotientByConstUnitSubalgebra (le_quotientByConstUnitSubalgebra R' _ (Cx.mem_adjoinedSubalgebra_of_mem_polynomialSubalgebra hD)) (by rw [hD1]; exact isUnitIn_one R')
    refine ⟨Cx.map_mem_adjoin_of_mem (Cx.hxA z hz), D⁻¹ * E₁, Subalgebra.mul_mem _ hDi (le_quotientByConstUnitSubalgebra R' _ (Cx.mem_adjoinedSubalgebra_of_mem_polynomialSubalgebra hE₁)), ?_⟩
    have e2 : ψ (i z) - C (i z) = C ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g))) * (D⁻¹ * E₁) := by
      calc ψ (i z) - C (i z) = D⁻¹ * (D * (ψ (i z) - C (i z))) := by rw [← mul_assoc, mul_comm D⁻¹, hDD, one_mul]
        _ = _ := by rw [e]; ring
    rw [← e2]; ring

theorem inv_mul_map_mem_quotientByConstUnitSubalgebra (R' : Subalgebra vk.integer K') : C (i h)⁻¹ * ψ (i h) ∈
    quotientByConstUnitSubalgebra R' (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ ⊔
      Algebra.adjoin vk.integer {(weightedPowerSum (RescaledExtensionHypotheses.clearedCoeff Cx) (scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
        (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))))
        (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree)}) := by
  obtain ⟨-, E, hE, hψE⟩ := Cx.adjoin_insert_le_constAddMulSubalgebra R' Cx.D.mem_adjoin_insert
  rw [hψE, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ Cx.map_h_ne_zero, map_one,
    ← map_mul (C : K' →+* MvPowerSeries σ K') (i h)⁻¹
      ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g)))]
  have : (i h)⁻¹ * ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g))) ∈
      Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}) := by
    rw [mul_comm, ← pow_one (i h)⁻¹, Cx.scale_mul_mul_inv_pow_eq 1 (by have := Cx.hN; omega)]
    exact Subalgebra.mul_mem _ Cx.div_pow_mem_adjoin (Cx.map_mem_adjoin_of_mem (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ Cx.h_mem_adjoin _) (Cx.adjoin_insert_le_adjoin Cx.D.h'B)))
  exact Subalgebra.add_mem _ (Subalgebra.one_mem _) (Subalgebra.mul_mem _ (Cx.C_mem_quotientByConstUnitSubalgebra R' this) hE)

theorem map_generator_mem_quotientByConstUnitSubalgebra (R' : Subalgebra vk.integer K') {z : K} (hz : z ∈ s) : ψ (i z) ∈
    quotientByConstUnitSubalgebra R' (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ ⊔
      Algebra.adjoin vk.integer {(weightedPowerSum (RescaledExtensionHypotheses.clearedCoeff Cx) (scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
        (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))))
        (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree)}) := by
  obtain ⟨-, E, hE, hψE⟩ := Cx.adjoin_insert_le_constAddMulSubalgebra R' (Cx.hm z hz)
  obtain ⟨hU, hU1⟩ := Cx.inv_mul_map_mem_and_constantCoeff_eq_one
  set U := C (i h)⁻¹ * ψ (i h) with hUdef
  obtain ⟨hUi, hUU⟩ := inv_mem_quotientByConstUnitSubalgebra (Cx.inv_mul_map_mem_quotientByConstUnitSubalgebra R') (by rw [hU1]; exact isUnitIn_one R')
  have hih : ψ (i h) = C (i h) * U := by
    rw [hUdef, ← mul_assoc, ← map_mul, mul_inv_cancel₀ Cx.map_h_ne_zero, map_one, one_mul]
  have e1 : ψ (i (h ^ m * z)) = C (i h) ^ m * U ^ m * ψ (i z) := by
    rw [map_mul i, map_mul ψ, map_pow i, map_pow ψ, hih, mul_pow]
  have hV : C ((i h)⁻¹) ^ m * C (i h) ^ m = (1 : MvPowerSeries σ K') := by
    rw [← mul_pow, ← map_mul, inv_mul_cancel₀ Cx.map_h_ne_zero, map_one, one_pow]
  have e2 : ψ (i z) = U⁻¹ ^ m * (C ((i h)⁻¹) ^ m * ψ (i (h ^ m * z))) := by
    rw [e1]
    have hUm : U⁻¹ ^ m * U ^ m = 1 := by rw [← mul_pow, mul_comm, hUU, one_pow]
    calc ψ (i z) = (U⁻¹ ^ m * U ^ m) * (C ((i h)⁻¹) ^ m * C (i h) ^ m) * ψ (i z) := by
          rw [hUm, hV, one_mul, one_mul]
      _ = _ := by ring
  rw [e2, hψE]
  have e3 : (C ((i h)⁻¹) ^ m : MvPowerSeries σ K') * (C (i (h ^ m * z)) +
        C ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g))) * E) =
      C (i z) + C ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g)) * ((i h)⁻¹) ^ m) * E := by
    rw [mul_add, ← map_pow, ← map_mul, ← mul_assoc, ← map_mul, map_mul i, map_pow i, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ Cx.map_h_ne_zero, one_pow, one_mul, mul_comm (((i h)⁻¹) ^ m)]
  rw [e3, Cx.scale_mul_mul_inv_pow_eq m (by have := Cx.hN; omega)]
  refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hUi _) (Subalgebra.add_mem _
    (Cx.C_mem_quotientByConstUnitSubalgebra R' (Cx.map_mem_adjoin_of_mem (Algebra.subset_adjoin hz))) (Subalgebra.mul_mem _ (Cx.C_mem_quotientByConstUnitSubalgebra R' ?_) hE))
  exact Subalgebra.mul_mem _ Cx.div_pow_mem_adjoin (Cx.map_mem_adjoin_of_mem (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ Cx.h_mem_adjoin _) (Cx.adjoin_insert_le_adjoin Cx.D.h'B)))

theorem le_comap_quotientByConstUnitSubalgebra (R' : Subalgebra vk.integer K') :
    Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}) ≤
    (quotientByConstUnitSubalgebra R' (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ ⊔
      Algebra.adjoin vk.integer {(weightedPowerSum (RescaledExtensionHypotheses.clearedCoeff Cx) (scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
        (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))))
        (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree)})).comap
      (AlgHom.restrictScalars vk.integer ψ) := by
  have hA : Algebra.adjoin vk.integer (s : Set K) ≤
      (quotientByConstUnitSubalgebra R' (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ ⊔
      Algebra.adjoin vk.integer {(weightedPowerSum (RescaledExtensionHypotheses.clearedCoeff Cx) (scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
        (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))))
        (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree)})).comap
        (AlgHom.restrictScalars vk.integer (ψ.comp i)) :=
    Algebra.adjoin_le fun z hz => Cx.map_generator_mem_quotientByConstUnitSubalgebra R' hz
  apply Algebra.adjoin_le
  rintro _ (⟨a, ha, rfl⟩ | hu)
  · exact hA ha
  · rw [Set.mem_singleton_iff] at hu
    rw [hu]
    refine (Subalgebra.mem_comap _ _ _).2 ?_
    rw [AlgHom.restrictScalars_apply, Cx.map_div_pow_eq]
    obtain ⟨hU, hU1⟩ := Cx.inv_mul_map_mem_and_constantCoeff_eq_one
    obtain ⟨hUi, -⟩ := inv_mem_quotientByConstUnitSubalgebra (Cx.inv_mul_map_mem_quotientByConstUnitSubalgebra R') (by rw [hU1]; exact isUnitIn_one R')
    exact Subalgebra.mul_mem _ (Cx.C_mem_quotientByConstUnitSubalgebra R' Cx.div_pow_mem_adjoin) (Subalgebra.pow_mem _ hUi _)

end RescaledExtensionHypotheses

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
