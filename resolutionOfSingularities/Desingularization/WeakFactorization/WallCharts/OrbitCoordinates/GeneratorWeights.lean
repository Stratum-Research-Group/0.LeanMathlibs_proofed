import Desingularization.WeakFactorization.WallCharts.OrbitCoordinates.Indices
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts.OrbitCoordinates
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord Desingularization.WeakFactorization
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {F : GradedExtension k K L} {Wd : Wall F Y I} {R0 : Subalgebra k K}
variable (o : OrbitPoint F Wd R0) (lam : ℤ) (ν : Lˣ) (we : Fin o.logCoords.r → ℤ) (wy : Fin o.logCoords.c → ℤ)
variable (hb : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hν : _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (ν : L)) (hy0 : ∀ j, o.logCoords.y j ≠ 0)

theorem isLocalSubalgebra_localAlgebra (hb : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra o.localAlgebra := by
  exact IdealSheaves.isLocalSubalgebra_of_mem_spec hb o.6

theorem forall_generatorIndex_of_cases {P : Fin (generatorCount o lam wy) → Prop}
    (h1 : ∀ j : Fin (o.logCoords.r + twistedCount o lam wy), P (Fin.castAdd (parameterCount lam) j))
    (h2 : ∀ j : Fin (parameterCount lam), P (Fin.natAdd (o.logCoords.r + twistedCount o lam wy) j)) : ∀ j, P j := by
  intro j
  exact Fin.addCases (motive := P) h1 h2 j

private theorem not_isUnitIn_mul_unit {S : Subalgebra k L} {c : L}
    (hc : c ∈ _root_.Desingularization.LogRegularModels.nonUnits S) (hc0 : c ≠ 0) {v : Lˣ} (hv : (v : L) ∈ S) :
    ¬ _root_.Desingularization.LogRegularModels.IsUnitIn S (c * (v : L)) := by
  obtain ⟨hcS, hcn⟩ := hc
  intro h
  obtain ⟨-, -, h3⟩ := h
  apply hcn
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  refine ⟨hcS, hc0, ?_⟩
  have e : c⁻¹ = (c * (v : L))⁻¹ * (v : L) := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ (Units.ne_zero v), mul_one]
  rw [e]
  exact S.mul_mem h3 hv

include hb hν in
theorem not_isUnitIn_generators_of_lt (j : Fin (generatorCount o lam wy)) (hj : (j : ℕ) < o.logCoords.r + twistedCount o lam wy) :
    ¬ _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (generators o lam ν we wy hy0 j : L) := by
  intro h
  cases j using Fin.addCases with
  | right i => simp only [Fin.val_natAdd] at hj; omega
  | left i =>
    cases i using Fin.addCases with
    | left i =>
      simp only [generators, Fin.append_left, reducedMonomialCoord, Units.val_mul] at h
      exact not_isUnitIn_mul_unit (monomialCoord_mem_nonunits o i) (Units.ne_zero _)
        (parameter_zpow_mem o ν hν _) h
    | right i =>
      simp only [generators, Fin.append_left, Fin.append_right, reducedFreeCoord, Units.val_mul,
        Units.val_mk0] at h
      exact not_isUnitIn_mul_unit (freeCoord_mem_nonunits o _) (hy0 _) (parameter_zpow_mem o ν hν _) h

theorem generators_parameterIndex (j : Fin (parameterCount lam)) : generators o lam ν we wy hy0 (Fin.natAdd (o.logCoords.r + twistedCount o lam wy) j) = ν := by
  unfold generators
  exact Fin.append_right _ _ j

theorem generatorWeight_parameterIndex (j : Fin (parameterCount lam)) : generatorWeight o lam we wy (Fin.natAdd (o.logCoords.r + twistedCount o lam wy) j) = lam := by
  unfold generatorWeight
  exact Fin.append_right _ _ j

theorem ne_zero_of_parameterIndex (j : Fin (parameterCount lam)) : lam ≠ 0 := by
  intro h
  have hp := parameterCount_eq_zero lam h
  have hj := j.2
  omega

include hν in
theorem isUnitIn_generators_of_le (j : Fin (generatorCount o lam wy)) (hj : o.logCoords.r + twistedCount o lam wy ≤ (j : ℕ)) :
    _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (generators o lam ν we wy hy0 j : L) := by
  cases j using Fin.addCases with
  | left i => simp only [Fin.val_castAdd] at hj; omega
  | right i => rw [generators_parameterIndex]; exact hν

theorem generatorWeight_ne_zero_of_le (j : Fin (generatorCount o lam wy)) (hj : o.logCoords.r + twistedCount o lam wy ≤ (j : ℕ)) : generatorWeight o lam we wy j ≠ 0 := by
  cases j using Fin.addCases with
  | left i => simp only [Fin.val_castAdd] at hj; omega
  | right i => rw [generatorWeight_parameterIndex]; exact ne_zero_of_parameterIndex (lam := lam) (j := i)

theorem sum_generatorIndex (f : Fin (generatorCount o lam wy) → ℤ) : ∑ j, f j =
    ∑ j : Fin (o.logCoords.r + twistedCount o lam wy), f (Fin.castAdd (parameterCount lam) j) +
      ∑ j : Fin (parameterCount lam), f (Fin.natAdd (o.logCoords.r + twistedCount o lam wy) j) := by
  exact Fin.sum_univ_add f

theorem exists_weight_combination_of_isUnitIn (hL : ∀ (a : L) w, _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra a → Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement w a → ∃ n : ℤ, w = n * lam) (x : L) (w : ℤ)
    (hx : _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra x) (hxw : Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement w x) :
    ∃ m : Fin (generatorCount o lam wy) → ℤ, (∀ j : Fin (generatorCount o lam wy), (j : ℕ) < o.logCoords.r + twistedCount o lam wy → m j = 0) ∧
      ∑ j, generatorWeight o lam we wy j * m j = w := by
  obtain ⟨n, rfl⟩ := hL x w hx hxw
  refine ⟨Fin.addCases (motive := fun _ => ℤ) (fun _ => 0) (fun _ => n), ?_, ?_⟩
  · intro j hj
    cases j using Fin.addCases with
    | left i => simp
    | right i => simp only [Fin.val_natAdd] at hj; omega
  · rw [sum_generatorIndex]
    simp only [Fin.addCases_left, Fin.addCases_right, mul_zero, Finset.sum_const_zero, zero_add,
      generatorWeight_parameterIndex, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases eq_or_ne lam 0 with h | h
    · simp [h]
    · rw [parameterCount_eq_one lam h]; push_cast; ring

theorem generatorWeight_not_mem_unitWeights (j : Fin (generatorCount o lam wy)) (h1 : o.logCoords.r ≤ (j : ℕ)) (h2 : (j : ℕ) < o.logCoords.r + twistedCount o lam wy) :
    generatorWeight o lam we wy j ≠ 0 ∧ ∀ m : Fin (generatorCount o lam wy) → ℤ, (∀ i : Fin (generatorCount o lam wy), (i : ℕ) < o.logCoords.r + twistedCount o lam wy → m i = 0) →
      ∑ i, generatorWeight o lam we wy i * m i ≠ generatorWeight o lam we wy j := by
  cases j using Fin.addCases with
  | right i => simp only [Fin.val_natAdd] at h2; omega
  | left j =>
    cases j using Fin.addCases with
    | left i => simp only [Fin.val_castAdd] at h1; omega
    | right i =>
      have hw : generatorWeight o lam we wy (Fin.castAdd _ (Fin.natAdd _ i)) =
          wy (twistedIndexEquiv o lam wy i).1 % lam := by
        simp only [generatorWeight, Fin.append_left, Fin.append_right]
      have hne := (twistedIndexEquiv o lam wy i).2
      rw [hw]
      refine ⟨hne, fun m hm hsum => hne ?_⟩
      have h0 : ∀ x : Fin (o.logCoords.r + twistedCount o lam wy), m (Fin.castAdd (parameterCount lam) x) = 0 :=
        fun x => hm _ (by simp)
      rw [sum_generatorIndex] at hsum
      simp only [h0, mul_zero, Finset.sum_const_zero, zero_add, generatorWeight_parameterIndex] at hsum
      rw [← Finset.mul_sum] at hsum
      have h3 : wy (twistedIndexEquiv o lam wy i).1 % lam % lam = 0 := by
        rw [← hsum]; exact Int.mul_emod_right _ _
      rwa [Int.emod_emod] at h3

end Desingularization.WeakFactorization.WallCharts.OrbitCoordinates
