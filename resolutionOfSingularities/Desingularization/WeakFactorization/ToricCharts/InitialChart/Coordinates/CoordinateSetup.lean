import Desingularization.WeakFactorization.ToricCharts.InitialChart.UnitProjection
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricCharts.InitialChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def weightProjection (C : ToricChart k K) (χ : Fin C.dim → ℤ) : (Fin C.dim → ℤ) →+ (Fin C.dim → ℤ) where
  toFun m := m - C.weight m • χ
  map_zero' := by rw [weight_zero, zero_smul, sub_zero]
  map_add' x y := by simp only [weight_add, add_smul]; abel

theorem weightProjection_apply (C : ToricChart k K) (χ m : Fin C.dim → ℤ) : weightProjection C χ m = m - C.weight m • χ := rfl

theorem weight_weightProjection (C : ToricChart k K) {χ : Fin C.dim → ℤ} (hχ : C.weight χ = 1) (m : Fin C.dim → ℤ) : C.weight (weightProjection C χ m) = 0 := by
  rw [weightProjection_apply, weight_sub, weight_zsmul, hχ, mul_one, sub_self]

theorem weightProjection_of_weight_zero (C : ToricChart k K) (χ : Fin C.dim → ℤ) {m : Fin C.dim → ℤ} (hm : C.weight m = 0) : weightProjection C χ m = m := by
  rw [weightProjection_apply, hm, zero_smul, sub_zero]

structure Coordinates (C : ToricChart k K) (R : Subalgebra k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) where
  torusPoint : ToricPoint C R D
  parameterRank : ℕ
  freeRank : ℕ
  latticeEquiv : AddSubgroup.closure (torusPoint.faceMonoid : Set (Fin C.dim → ℤ)) ≃+ (Fin parameterRank → ℤ) × (Fin freeRank → ℤ)
  mem_cone_iff_latticeEquiv_nonneg : ∀ q : AddSubgroup.closure (torusPoint.faceMonoid : Set (Fin C.dim → ℤ)), (q : Fin C.dim → ℤ) ∈ torusPoint.faceMonoid ↔ ∀ i, 0 ≤ (latticeEquiv q).1 i
  character : Fin C.dim → ℤ
  weight_character : C.weight character = 1
  unitProjection_mem_lattice : ∀ m, C.weight m = 0 → unitProjection torusPoint m ∈ AddSubgroup.closure (torusPoint.faceMonoid : Set (Fin C.dim → ℤ))

namespace Coordinates
variable {C : ToricChart k K} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (S : Coordinates C R D)

abbrev lattice := AddSubgroup.closure (S.torusPoint.faceMonoid : Set (Fin C.dim → ℤ))

def toLattice : (Fin C.dim → ℤ) →+ S.lattice where
  toFun m := ⟨unitProjection S.torusPoint (weightProjection C S.character m), S.unitProjection_mem_lattice _ (weight_weightProjection C S.weight_character m)⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; simp

def coordinates : (Fin C.dim → ℤ) →+ (Fin S.parameterRank → ℤ) × (Fin S.freeRank → ℤ) := S.latticeEquiv.toAddMonoidHom.comp S.toLattice

def parameterCoordinate (i : Fin S.parameterRank) : (Fin C.dim → ℤ) →+ ℤ :=
  (Pi.evalAddMonoidHom (fun _ => ℤ) i).comp ((AddMonoidHom.fst _ _).comp S.coordinates)
def freeCoordinate (l : Fin S.freeRank) : (Fin C.dim → ℤ) →+ ℤ :=
  (Pi.evalAddMonoidHom (fun _ => ℤ) l).comp ((AddMonoidHom.snd _ _).comp S.coordinates)
def unitCoordinate (j : Fin C.dim) : (Fin C.dim → ℤ) →+ ℤ := (Pi.evalAddMonoidHom (fun _ => ℤ) j).comp (weightProjection C S.character)

def parameterVector (i : Fin S.parameterRank) : Fin C.dim → ℤ := ((S.latticeEquiv.symm (Pi.single i 1, 0) : S.lattice) : Fin C.dim → ℤ)
def freeVector (l : Fin S.freeRank) : Fin C.dim → ℤ := ((S.latticeEquiv.symm (0, Pi.single l 1) : S.lattice) : Fin C.dim → ℤ)

theorem parameterCoordinate_apply (i : Fin S.parameterRank) (m) : S.parameterCoordinate i m = (S.coordinates m).1 i := rfl
theorem freeCoordinate_apply (l : Fin S.freeRank) (m) : S.freeCoordinate l m = (S.coordinates m).2 l := rfl
theorem unitCoordinate_apply (j : Fin C.dim) {m : Fin C.dim → ℤ} (hm : C.weight m = 0) : S.unitCoordinate j m = m j := by
  show (weightProjection C S.character m) j = m j
  rw [weightProjection_of_weight_zero C _ hm]

theorem coordinates_of_weight_zero {m : Fin C.dim → ℤ} (hm : C.weight m = 0) : S.coordinates m = S.latticeEquiv ⟨unitProjection S.torusPoint m, S.unitProjection_mem_lattice m hm⟩ := by
  show S.latticeEquiv (S.toLattice m) = _
  congr 1
  apply Subtype.ext
  show unitProjection S.torusPoint (weightProjection C S.character m) = _
  rw [weightProjection_of_weight_zero C _ hm]

theorem coordinates_of_mem_lattice (q : S.lattice) : S.coordinates q = S.latticeEquiv q := by
  have hw : C.weight (q : Fin C.dim → ℤ) = 0 := weight_of_mem_lattice S.torusPoint q.2
  rw [S.coordinates_of_weight_zero hw]
  congr 1
  apply Subtype.ext
  exact unitProjection_of_apply_eq_zero S.torusPoint (lattice_apply_unit_eq_zero S.torusPoint q.2)

theorem parameterVector_mem_lattice (i : Fin S.parameterRank) : S.parameterVector i ∈ S.lattice := by
  exact (S.latticeEquiv.symm (Pi.single i 1, 0)).2
theorem freeVector_mem_lattice (l : Fin S.freeRank) : S.freeVector l ∈ S.lattice := by
  exact (S.latticeEquiv.symm (0, Pi.single l 1)).2

theorem parameterVector_mem_monoid (i : Fin S.parameterRank) : S.parameterVector i ∈ S.torusPoint.faceMonoid := by
  refine (S.mem_cone_iff_latticeEquiv_nonneg ⟨S.parameterVector i, S.parameterVector_mem_lattice i⟩).2 ?_
  intro i'
  have h : S.latticeEquiv ⟨S.parameterVector i, S.parameterVector_mem_lattice i⟩ = (Pi.single i 1, 0) := by
    simp only [parameterVector, Subtype.coe_eta, AddEquiv.apply_symm_apply]
  rw [h]
  by_cases hi : i' = i <;> simp [hi]

theorem parameterCoordinate_parameterVector (i i' : Fin S.parameterRank) : S.parameterCoordinate i (S.parameterVector i') = if i = i' then 1 else 0 := by
  rw [parameterCoordinate_apply, parameterVector, coordinates_of_mem_lattice, AddEquiv.apply_symm_apply]
  exact Pi.single_apply i' (1 : ℤ) i
theorem freeCoordinate_parameterVector (l : Fin S.freeRank) (i' : Fin S.parameterRank) : S.freeCoordinate l (S.parameterVector i') = 0 := by
  rw [freeCoordinate_apply, parameterVector, coordinates_of_mem_lattice, AddEquiv.apply_symm_apply]
  rfl
theorem parameterCoordinate_freeVector (i : Fin S.parameterRank) (l' : Fin S.freeRank) : S.parameterCoordinate i (S.freeVector l') = 0 := by
  rw [parameterCoordinate_apply, freeVector, coordinates_of_mem_lattice, AddEquiv.apply_symm_apply]
  rfl
theorem freeCoordinate_freeVector (l l' : Fin S.freeRank) : S.freeCoordinate l (S.freeVector l') = if l = l' then 1 else 0 := by
  rw [freeCoordinate_apply, freeVector, coordinates_of_mem_lattice, AddEquiv.apply_symm_apply]
  exact Pi.single_apply l' (1 : ℤ) l

theorem coordinates_unitVector {j : Fin C.dim} (hj : j ∈ S.torusPoint.freeCoords) : S.coordinates (S.torusPoint.freeGenerator j) = 0 := by
  have hw : C.weight (S.torusPoint.freeGenerator j) = 0 := (S.torusPoint.freeGenerator_spec j hj).1
  have h0 : S.toLattice (S.torusPoint.freeGenerator j) = 0 := by
    apply Subtype.ext
    show unitProjection S.torusPoint (weightProjection C S.character _) = 0
    rw [weightProjection_of_weight_zero C _ hw, unitProjection_unitVector _ hj]
  show S.latticeEquiv (S.toLattice _) = 0
  rw [h0, map_zero]
theorem parameterCoordinate_unitVector (i : Fin S.parameterRank) {j : Fin C.dim} (hj : j ∈ S.torusPoint.freeCoords) : S.parameterCoordinate i (S.torusPoint.freeGenerator j) = 0 := by
  rw [parameterCoordinate_apply, S.coordinates_unitVector hj]
  rfl
theorem freeCoordinate_unitVector (l : Fin S.freeRank) {j : Fin C.dim} (hj : j ∈ S.torusPoint.freeCoords) : S.freeCoordinate l (S.torusPoint.freeGenerator j) = 0 := by
  rw [freeCoordinate_apply, S.coordinates_unitVector hj]
  rfl
theorem unitCoordinate_unitVector {j j' : Fin C.dim} (hj : j ∈ S.torusPoint.freeCoords) (hj' : j' ∈ S.torusPoint.freeCoords) :
    S.unitCoordinate j' (S.torusPoint.freeGenerator j) = if j = j' then 1 else 0 := by
  rw [S.unitCoordinate_apply j' (S.torusPoint.freeGenerator_spec j hj).1]
  exact unitVector_apply S.torusPoint hj hj'
theorem unitCoordinate_parameterVector {j : Fin C.dim} (hj : j ∈ S.torusPoint.freeCoords) (i : Fin S.parameterRank) : S.unitCoordinate j (S.parameterVector i) = 0 := by
  rw [S.unitCoordinate_apply j (weight_of_mem_lattice S.torusPoint (S.parameterVector_mem_lattice i))]
  exact lattice_apply_unit_eq_zero S.torusPoint (S.parameterVector_mem_lattice i) j hj
theorem unitCoordinate_freeVector {j : Fin C.dim} (hj : j ∈ S.torusPoint.freeCoords) (l : Fin S.freeRank) : S.unitCoordinate j (S.freeVector l) = 0 := by
  rw [S.unitCoordinate_apply j (weight_of_mem_lattice S.torusPoint (S.freeVector_mem_lattice l))]
  exact lattice_apply_unit_eq_zero S.torusPoint (S.freeVector_mem_lattice l) j hj

theorem weight_parameterVector (i : Fin S.parameterRank) : C.weight (S.parameterVector i) = 0 := by
  exact weight_of_mem_lattice S.torusPoint (S.parameterVector_mem_lattice i)
theorem weight_freeVector (l : Fin S.freeRank) : C.weight (S.freeVector l) = 0 := by
  exact weight_of_mem_lattice S.torusPoint (S.freeVector_mem_lattice l)

theorem mem_positiveCone_iff {m : Fin C.dim → ℤ} (hm : C.weight m = 0) :
    m ∈ positiveCone S.torusPoint ↔ (∀ i, 0 ≤ S.parameterCoordinate i m) ∧ ∀ j ∈ S.torusPoint.freeCoords, 0 ≤ m j := by
  have hc := S.coordinates_of_weight_zero hm
  have hq := S.mem_cone_iff_latticeEquiv_nonneg ⟨unitProjection S.torusPoint m, S.unitProjection_mem_lattice m hm⟩
  rw [← hc] at hq
  constructor
  · intro h
    obtain ⟨hu, hj, -⟩ := properties_of_mem_positiveCone S.torusPoint h
    exact ⟨fun i => hq.1 hu i, hj⟩
  · rintro ⟨hi, hj⟩
    exact mem_positiveCone_of S.torusPoint (hq.2 hi) hj

theorem eq_sum_of_weight_zero {m : Fin C.dim → ℤ} (hm : C.weight m = 0) :
    m = ∑ i, S.parameterCoordinate i m • S.parameterVector i + ∑ l, S.freeCoordinate l m • S.freeVector l + ∑ j ∈ S.torusPoint.freeCoords, m j • S.torusPoint.freeGenerator j := by
  have key : ∀ x : (Fin S.parameterRank → ℤ) × (Fin S.freeRank → ℤ),
      ((S.latticeEquiv.symm x : S.lattice) : Fin C.dim → ℤ)
        = ∑ i, x.1 i • S.parameterVector i + ∑ l, x.2 l • S.freeVector l := by
    intro x
    have hx : x = ∑ i, x.1 i • ((Pi.single i 1, 0) : (Fin S.parameterRank → ℤ) × (Fin S.freeRank → ℤ))
        + ∑ l, x.2 l • ((0, Pi.single l 1) : (Fin S.parameterRank → ℤ) × (Fin S.freeRank → ℤ)) := by
      ext j
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    simp only [map_add, map_sum, map_zsmul, AddSubgroup.coe_add, AddSubgroup.val_finsetSum,
      AddSubgroup.coe_zsmul, parameterVector, freeVector]
  have hu : unitProjection S.torusPoint m = ((S.latticeEquiv.symm (S.coordinates m) : S.lattice) : Fin C.dim → ℤ) := by
    rw [S.coordinates_of_weight_zero hm, AddEquiv.symm_apply_apply]
  calc m = unitProjection S.torusPoint m + ∑ j ∈ S.torusPoint.freeCoords, m j • S.torusPoint.freeGenerator j :=
        eq_unitProjection_add_sum S.torusPoint m
    _ = _ := by rw [hu, key]; rfl

end Coordinates

end Desingularization.WeakFactorization.ToricCharts.InitialChart
