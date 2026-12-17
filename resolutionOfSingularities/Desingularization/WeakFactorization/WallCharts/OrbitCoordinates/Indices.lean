import Desingularization.WeakFactorization.WallCharts.OrbitChartData.OrbitChartDefinitions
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

def parameterCount : ℕ := if lam = 0 then 0 else 1

abbrev twistedIndices := {j : Fin o.logCoords.c // wy j % lam ≠ 0}
abbrev untwistedIndices := {j : Fin o.logCoords.c // wy j % lam = 0}

noncomputable def twistedCount : ℕ := Fintype.card (twistedIndices o lam wy)
noncomputable def untwistedCount : ℕ := Fintype.card (untwistedIndices o lam wy)

noncomputable def twistedIndexEquiv : Fin (twistedCount o lam wy) ≃ twistedIndices o lam wy := (Fintype.equivFin _).symm
noncomputable def untwistedIndexEquiv : Fin (untwistedCount o lam wy) ≃ untwistedIndices o lam wy := (Fintype.equivFin _).symm

noncomputable def reducedMonomialCoord (i : Fin o.logCoords.r) : Lˣ := o.logCoords.e i * ν ^ (-(we i / lam))

noncomputable def reducedFreeCoord (hy0 : ∀ j, o.logCoords.y j ≠ 0) (j : Fin (twistedCount o lam wy)) : Lˣ :=
  Units.mk0 (o.logCoords.y (twistedIndexEquiv o lam wy j).1) (hy0 _) * ν ^ (-(wy (twistedIndexEquiv o lam wy j).1 / lam))

noncomputable abbrev generatorCount : ℕ := o.logCoords.r + twistedCount o lam wy + parameterCount lam

noncomputable def generators (hy0 : ∀ j, o.logCoords.y j ≠ 0) : Fin (generatorCount o lam wy) → Lˣ :=
  Fin.append (Fin.append (reducedMonomialCoord o lam ν we) (reducedFreeCoord o lam ν wy hy0)) (fun _ : Fin (parameterCount lam) => ν)

noncomputable def generatorWeight : Fin (generatorCount o lam wy) → ℤ :=
  Fin.append (Fin.append (fun i => we i % lam) (fun j => wy (twistedIndexEquiv o lam wy j).1 % lam)) (fun _ : Fin (parameterCount lam) => lam)

theorem parameterCount_le_one : parameterCount lam ≤ 1 := by
  unfold parameterCount
  split_ifs <;> simp

theorem parameterCount_eq_one (h : lam ≠ 0) : parameterCount lam = 1 := by
  simp [parameterCount, h]
theorem parameterCount_eq_zero (h : lam = 0) : parameterCount lam = 0 := by
  simp [parameterCount, h]

variable (hν : _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (ν : L)) (hνw : Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement lam (ν : L)) (hwe : ∀ i, Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement (we i) (o.logCoords.e i : L))
  (hwy : ∀ j, Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement (wy j) (o.logCoords.y j)) (hy0 : ∀ j, o.logCoords.y j ≠ 0)

theorem add_neg_ediv_mul_eq_emod (a : ℤ) : a + -(a / lam) * lam = a % lam := by
  rw [Int.emod_def]
  ring

private theorem gradingElement_ne_zero_aux (G : GradedExtension k K L) : G.gradingElement ≠ 0 := by
  intro h
  apply G.3
  rw [h]
  exact isAlgebraic_zero

private theorem hasMuWeight_mul_aux {i : K →ₐ[k] L} {μ : L} (hμ : μ ≠ 0) {a b : ℤ} {x y : L}
    (hx : Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ a x) (hy : Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ b y) : Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ (a + b) (x * y) := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨h, rfl⟩ := hy
  refine ⟨g * h, ?_⟩
  rw [map_mul, zpow_add₀ hμ]
  ring

private theorem hasMuWeight_zpow_aux {i : K →ₐ[k] L} {μ : L} {a : ℤ} {x : L}
    (hx : Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ a x) (z : ℤ) : Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ (a * z) (x ^ z) := by
  obtain ⟨g, rfl⟩ := hx
  exact ⟨g ^ z, by rw [mul_zpow, map_zpow₀, zpow_mul]⟩

include hνw hwe in
theorem hasWeight_reducedMonomialCoord (i : Fin o.logCoords.r) : Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement (we i % lam) (reducedMonomialCoord o lam ν we i : L) := by
  have e1 : we i % lam = we i + lam * -(we i / lam) := by
    rw [← add_neg_ediv_mul_eq_emod lam (we i)]
    ring
  have e2 : ((reducedMonomialCoord o lam ν we i : Lˣ) : L) = (o.logCoords.e i : L) * (ν : L) ^ (-(we i / lam)) := by
    rw [reducedMonomialCoord, Units.val_mul, Units.val_zpow_eq_zpow_val]
  rw [e1, e2]
  exact hasMuWeight_mul_aux (gradingElement_ne_zero_aux F) (hwe i) (hasMuWeight_zpow_aux hνw _)

include hνw hwy in
theorem hasWeight_reducedFreeCoord (j : Fin (twistedCount o lam wy)) :
    Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement (wy (twistedIndexEquiv o lam wy j).1 % lam) (reducedFreeCoord o lam ν wy hy0 j : L) := by
  have e1 : wy (twistedIndexEquiv o lam wy j).1 % lam = wy (twistedIndexEquiv o lam wy j).1 + lam * -(wy (twistedIndexEquiv o lam wy j).1 / lam) := by
    rw [← add_neg_ediv_mul_eq_emod lam (wy (twistedIndexEquiv o lam wy j).1)]
    ring
  have e2 : ((reducedFreeCoord o lam ν wy hy0 j : Lˣ) : L) = o.logCoords.y (twistedIndexEquiv o lam wy j).1 * (ν : L) ^ (-(wy (twistedIndexEquiv o lam wy j).1 / lam)) := by
    rw [reducedFreeCoord, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  rw [e1, e2]
  exact hasMuWeight_mul_aux (gradingElement_ne_zero_aux F) (hwy _) (hasMuWeight_zpow_aux hνw _)

include hνw hwe hwy in
theorem hasWeight_generators (j : Fin (generatorCount o lam wy)) : Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement (generatorWeight o lam we wy j) (generators o lam ν we wy hy0 j : L) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [generators, generatorWeight, Fin.append_left] using
        hasWeight_reducedMonomialCoord o lam ν we hνw hwe i
    · simpa [generators, generatorWeight, Fin.append_left, Fin.append_right] using
        hasWeight_reducedFreeCoord o lam ν wy hνw hwy hy0 i
  · simpa [generators, generatorWeight, Fin.append_right] using hνw

theorem monomialCoord_mem_nonunits (i : Fin o.logCoords.r) : (o.logCoords.e i : L) ∈ _root_.Desingularization.LogRegularModels.nonUnits o.localAlgebra := by
  rw [o.logCoords.maxl]
  unfold _root_.Desingularization.LogRegularModels.spanIn
  have hprod : ((∏ j, o.logCoords.e j ^ ((Pi.single i (1 : ℤ) : Fin o.logCoords.r → ℤ) j) : Lˣ) : L) = (o.logCoords.e i : L) := by
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
    simp
  refine Submodule.subset_span (Or.inl ⟨(Pi.single i (1 : ℤ) : Fin o.logCoords.r → ℤ), ?_, ?_, hprod.symm⟩)
  · rw [o.mem_exponentCone_iff_nonneg]
    intro j
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_apply, h]
  · intro h
    have := congrFun h i
    simp at this

theorem freeCoord_mem_nonunits (j : Fin o.logCoords.c) : o.logCoords.y j ∈ _root_.Desingularization.LogRegularModels.nonUnits o.localAlgebra := by
  rw [o.logCoords.maxl]
  unfold _root_.Desingularization.LogRegularModels.spanIn
  exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)

include hν in
theorem parameter_zpow_mem (z : ℤ) : ((ν ^ z : Lˣ) : L) ∈ o.localAlgebra := by
  rw [Units.val_zpow_eq_zpow_val]
  obtain ⟨h1, -, h2⟩ := hν
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact pow_mem h1 n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact pow_mem h2 _

include hν in
theorem generators_mem (j : Fin (generatorCount o lam wy)) : (generators o lam ν we wy hy0 j : L) ∈ o.localAlgebra := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [generators, Fin.append_left, reducedMonomialCoord, Units.val_mul]
      exact mul_mem (monomialCoord_mem_nonunits o i).1 (parameter_zpow_mem o ν hν _)
    · simp only [generators, Fin.append_left, Fin.append_right, reducedFreeCoord, Units.val_mul, Units.val_mk0]
      exact mul_mem (freeCoord_mem_nonunits o _).1 (parameter_zpow_mem o ν hν _)
  · simp only [generators, Fin.append_right]
    exact hν.1

end Desingularization.WeakFactorization.WallCharts.OrbitCoordinates
