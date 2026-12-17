import Desingularization.WeakFactorization.WallCharts.SmoothnessCriterion
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem invariant_of_graded_field (F : Desingularization.WeakFactorization.GradedExtension k K L) {A : Subalgebra k L} (h : F.grading.IsInvariant A) : Desingularization.SemistableReduction.BallFamilies.IsMuInvariant F.embedding F.gradingElement A := by
  intro f hf
  have hf' : f ∈ ⨆ l, F.grading.pc l ⊓ Subalgebra.toSubmodule A := h hf
  refine Submodule.iSup_induction (fun l => F.grading.pc l ⊓ Subalgebra.toSubmodule A)
    (motive := fun x => x ∈ Submodule.span k {g | g ∈ A ∧ IsMuHomogeneous F.embedding F.gradingElement g})
    hf' ?_ ?_ ?_
  · intro l x hx
    have hl : l = fun _ => l 0 := funext fun j => by rw [Subsingleton.elim j 0]
    have h1 : x ∈ F.grading.pc l := hx.1
    rw [hl] at h1
    exact Submodule.subset_span ⟨hx.2, l 0, (F.mem_grading_iff _ _).1 h1⟩
  · exact Submodule.zero_mem _
  · intro x y hx hy
    exact Submodule.add_mem _ hx hy

section
variable (i : K →ₐ[k] L) {μ : L} (ht : Transcendental i.fieldRange μ) (A : Subalgebra k L) (hinv : Desingularization.SemistableReduction.BallFamilies.IsMuInvariant i μ A)

noncomputable def weightProjection (n : ℤ) (x : A) : L :=
  letI := Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.gradedRing i μ A ht hinv
  ((DirectSum.decompose (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightComponent i μ A) x n : A) : L)

theorem weightProjection_mem (n : ℤ) (x : A) : weightProjection i ht A hinv n x ∈ A := by
  letI := gradedRing i μ A ht hinv
  show ((DirectSum.decompose (weightComponent i μ A) x n : A) : L) ∈ A
  exact Subtype.prop _

private theorem hasMuWeight_of_mem_weightComponent' {n : ℤ} {a : A}
    (h : a ∈ weightComponent i μ A n) : HasMuWeight i μ n (a : L) :=
  (WeightGrading.mem_weightPiece i μ n _).1 h

private theorem mem_weightComponent_of_hasMuWeight' {n : ℤ} {a : A}
    (h : HasMuWeight i μ n (a : L)) : a ∈ weightComponent i μ A n :=
  (WeightGrading.mem_weightPiece i μ n _).2 h

theorem weightProjection_weight (n : ℤ) (x : A) : Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ n (weightProjection i ht A hinv n x) := by
  letI := gradedRing i μ A ht hinv
  exact hasMuWeight_of_mem_weightComponent' i A (DirectSum.decompose (weightComponent i μ A) x n).2

theorem weightProjection_add (n : ℤ) (x y : A) : weightProjection i ht A hinv n (x + y) = weightProjection i ht A hinv n x + weightProjection i ht A hinv n y := by
  letI := gradedRing i μ A ht hinv
  show ((DirectSum.decompose (weightComponent i μ A) (x + y) n : A) : L) =
    ((DirectSum.decompose (weightComponent i μ A) x n : A) : L) +
      ((DirectSum.decompose (weightComponent i μ A) y n : A) : L)
  rw [DirectSum.decompose_add, DirectSum.add_apply]
  rfl

theorem weightProjection_zero (n : ℤ) : weightProjection i ht A hinv n 0 = 0 := by
  letI := gradedRing i μ A ht hinv
  show ((DirectSum.decompose (weightComponent i μ A) (0 : A) n : A) : L) = 0
  rw [DirectSum.decompose_zero]
  rfl

theorem weightProjection_of_weight_eq {n : ℤ} {x : A} (hx : Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ n (x : L)) : weightProjection i ht A hinv n x = x := by
  letI := gradedRing i μ A ht hinv
  show ((DirectSum.decompose (weightComponent i μ A) x n : A) : L) = x
  rw [DirectSum.decompose_of_mem_same _ (mem_weightComponent_of_hasMuWeight' i A hx)]

theorem weightProjection_of_weight_ne {n m : ℤ} {x : A} (hx : Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ n (x : L)) (h : m ≠ n) : weightProjection i ht A hinv m x = 0 := by
  letI := gradedRing i μ A ht hinv
  show ((DirectSum.decompose (weightComponent i μ A) x m : A) : L) = 0
  rw [DirectSum.decompose_of_mem_ne _ (mem_weightComponent_of_hasMuWeight' i A hx) (Ne.symm h)]
  rfl

theorem weightProjection_homogeneous_mul {n j : ℤ} {a : A} (ha : Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ n (a : L)) (b : A) :
    weightProjection i ht A hinv (n + j) (a * b) = a * weightProjection i ht A hinv j b := by
  letI := gradedRing i μ A ht hinv
  show ((DirectSum.decompose (weightComponent i μ A) (a * b) (n + j) : A) : L) =
    (a : L) * ((DirectSum.decompose (weightComponent i μ A) b j : A) : L)
  rw [DirectSum.coe_decompose_mul_add_of_left_mem _ (mem_weightComponent_of_hasMuWeight' i A ha)]
  rfl

theorem weightProjection_mul_homogeneous {n j : ℤ} (a : A) {b : A} (hb : Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ j (b : L)) :
    weightProjection i ht A hinv (n + j) (a * b) = weightProjection i ht A hinv n a * b := by
  letI := gradedRing i μ A ht hinv
  show ((DirectSum.decompose (weightComponent i μ A) (a * b) (n + j) : A) : L) =
    ((DirectSum.decompose (weightComponent i μ A) a n : A) : L) * (b : L)
  rw [DirectSum.coe_decompose_mul_add_of_right_mem _ (mem_weightComponent_of_hasMuWeight' i A hb)]
  rfl

theorem sum_weightProjection (y : A) : ∃ s : Finset ℤ, ∀ t : Finset ℤ, s ⊆ t → ∑ m ∈ t, weightProjection i ht A hinv m y = y := by
  letI := gradedRing i μ A ht hinv
  classical
  refine ⟨(DirectSum.decompose (weightComponent i μ A) y).support, fun t hst => ?_⟩
  have key : ∑ m ∈ t, ((DirectSum.decompose (weightComponent i μ A) y m : A)) = y := by
    rw [← Finset.sum_subset hst]
    · exact DirectSum.sum_support_decompose _ y
    · intro m _ hm
      simp only [DFinsupp.mem_support_iff, not_not] at hm
      simp [hm]
  have e := congrArg A.val key
  rw [map_sum] at e
  exact e

theorem homogeneous_mul_weightProjection {w : ℤ} {x : L} (hx : Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ w x) {y z : A} (hxyz : x * (y : L) = z) (n : ℤ) :
    x * weightProjection i ht A hinv n y = weightProjection i ht A hinv (n + w) z := by
  have hμ : μ ≠ 0 := fun h0 => ht (h0 ▸ isAlgebraic_zero)
  have hmul : ∀ m, x * weightProjection i ht A hinv m y ∈ WeightGrading.weightPiece i μ (m + w) := by
    intro m
    obtain ⟨g, hg⟩ := hx
    obtain ⟨g', hg'⟩ := weightProjection_weight i ht A hinv m y
    rw [WeightGrading.mem_weightPiece]
    exact ⟨g' * g, by rw [hg', hg, map_mul, zpow_add₀ hμ]; ring⟩
  have hz : ∀ m, weightProjection i ht A hinv (m + w) z ∈ WeightGrading.weightPiece i μ (m + w) :=
    fun m => (WeightGrading.mem_weightPiece i μ _ _).2 (weightProjection_weight i ht A hinv _ z)
  classical
  obtain ⟨s, hs⟩ := sum_weightProjection i ht A hinv y
  obtain ⟨s', hs'⟩ := sum_weightProjection i ht A hinv z
  obtain ⟨U, hU⟩ : ∃ U : Finset ℤ, U = insert n (s ∪ s'.image (fun j => j - w)) := ⟨_, rfl⟩
  have hy : ∑ m ∈ U, weightProjection i ht A hinv m y = y :=
    hs U (fun m hm => by rw [hU]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hm))
  have hz' : ∑ m ∈ U, weightProjection i ht A hinv (m + w) z = z := by
    have e := Finset.sum_image (s := U) (f := fun j => weightProjection i ht A hinv j z)
      (g := fun m => m + w) (by intro a _ b _ hab; exact add_right_cancel hab)
    rw [← e]
    refine hs' _ (fun j hj => Finset.mem_image.2 ⟨j - w, ?_, by ring⟩)
    rw [hU]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
  have htot : ∑ m ∈ U, (x * weightProjection i ht A hinv m y - weightProjection i ht A hinv (m + w) z) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hy, hz', hxyz, sub_self]
  have hnU : n ∈ U := by rw [hU]; exact Finset.mem_insert_self _ _
  rw [← Finset.add_sum_erase _ _ hnU] at htot
  have h1 : x * weightProjection i ht A hinv n y - weightProjection i ht A hinv (n + w) z ∈
      WeightGrading.weightPiece i μ (n + w) := sub_mem (hmul n) (hz n)
  have h2 : x * weightProjection i ht A hinv n y - weightProjection i ht A hinv (n + w) z ∈
      ⨆ j, ⨆ (_ : j ≠ n + w), WeightGrading.weightPiece i μ j := by
    rw [eq_neg_of_add_eq_zero_left htot]
    refine neg_mem (Submodule.sum_mem _ fun m hm => ?_)
    have hmn : m ≠ n := Finset.ne_of_mem_erase hm
    exact Submodule.mem_iSup_of_mem (m + w)
      (Submodule.mem_iSup_of_mem (fun h => hmn (add_right_cancel h)) (sub_mem (hmul m) (hz m)))
  exact sub_eq_zero.1
    (Submodule.disjoint_def.1 (WeightGrading.iSupIndep_weightPiece i μ ht (n + w)) _ h1 h2)

variable (R0 : Subalgebra k K) (hb : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R0)

def contractionIdeal : Ideal A where
  carrier := {a | ∀ b : A, weightProjection i ht A hinv 0 (a * b) ∈ i '' _root_.Desingularization.LogRegularModels.nonUnits R0}
  add_mem' := by
    intro a a' ha ha' b
    obtain ⟨g, hg, e⟩ := ha b
    obtain ⟨g', hg', e'⟩ := ha' b
    refine ⟨g + g', ?_, ?_⟩
    · rw [← hb.nonU_add hloc]
      exact Submodule.add_mem _ (Submodule.subset_span hg) (Submodule.subset_span hg')
    · rw [add_mul, weightProjection_add, map_add, e, e']
  zero_mem' := by
    intro b
    refine ⟨0, ⟨R0.zero_mem, fun h => h.2.1 rfl⟩, ?_⟩
    rw [zero_mul, weightProjection_zero, map_zero]
  smul_mem' := by
    intro c a ha b
    have := ha (c * b)
    rwa [show a * (c * b) = (c • a) * b by rw [smul_eq_mul]; ring] at this

theorem mem_contractionIdeal {a : A} : a ∈ contractionIdeal i ht A hinv R0 hb hloc ↔ ∀ b : A, weightProjection i ht A hinv 0 (a * b) ∈ i '' _root_.Desingularization.LogRegularModels.nonUnits R0 := by
  exact Iff.rfl

end
end Desingularization.WeakFactorization.WallCharts
