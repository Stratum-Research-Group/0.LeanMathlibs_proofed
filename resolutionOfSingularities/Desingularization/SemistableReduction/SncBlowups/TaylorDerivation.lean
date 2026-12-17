import Desingularization.SemistableReduction.SncBlowups.LogCoordinateMonomials
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals
universe u

open MvPowerSeries
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem radical_spanIn (R : Subalgebra k K) (S : Set K) : Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.radical R S := by
  simp only [Desingularization.LogRegularModels.radical, Desingularization.LogRegularModels.spanIn, Submodule.span_eq]

theorem range_append {α : Type u} {m n : ℕ} (a : Fin m → α) (b : Fin n → α) :
    Set.range (Fin.append a b) = Set.range a ∪ Set.range b := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left j => exact Or.inl ⟨j, (Fin.append_left a b j).symm⟩
    | right j => exact Or.inr ⟨j, (Fin.append_right a b j).symm⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd n j, Fin.append_left a b j⟩
    · exact ⟨Fin.natAdd m j, Fin.append_right a b j⟩

noncomputable def forgetBoundary {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hC : IsSncLogCoord C) :
    Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.spanIn R {1}) where
  r := 0
  c := C.r + C.c
  d := C.d
  e := fun i => i.elim0
  Q := ⊤
  y := Fin.append (fun i => (C.e i : K)) C.y
  W := C.W
  fg := (AddSubmonoid.fg_iff (⊤ : AddSubmonoid (Fin 0 → ℤ))).2 ⟨∅, by
    rw [AddSubmonoid.closure_empty]
    ext a
    rw [Subsingleton.elim a 0]
    simp, Set.finite_empty⟩
  sat := fun _ _ _ _ => AddSubmonoid.mem_top _
  gen := by
    ext a
    simp only [AddSubgroup.mem_top, iff_true]
    rw [Subsingleton.elim a 0]; exact zero_mem _
  maxl := by
    rw [nonunits_eq_spanIn C hC, range_append]
    congr 1
    ext f
    simp only [Set.mem_union, Set.mem_setOf_eq, AddSubmonoid.mem_top, true_and]
    constructor
    · intro h; exact Or.inr h
    · rintro (⟨a, ha, -⟩ | h)
      · exact absurd (Subsingleton.elim a 0) ha
      · exact h
  res := C.res
  sep := C.sep
  dim := by rw [C.dim]; congr 1; omega
  bdry := ⟨0, AddSubmonoid.mem_top _, fun _ _ => ⟨0, AddSubmonoid.mem_top _⟩, by
    rw [radical_spanIn]; simp⟩

theorem free_r {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hC : IsSncLogCoord C) : (forgetBoundary C hC).r = 0 := rfl

theorem free_y {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hC : IsSncLogCoord C) :
    (forgetBoundary C hC).y = Fin.append (fun i => (C.e i : K)) C.y := rfl

theorem free_W {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hC : IsSncLogCoord C) : (forgetBoundary C hC).W = C.W := rfl

theorem coeff_single_mul {σ : Type} (F G : MvPowerSeries σ K) (i : σ) :
    coeff (Finsupp.single i 1) (F * G) =
      constantCoeff F * coeff (Finsupp.single i 1) G + coeff (Finsupp.single i 1) F * constantCoeff G := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ, coeff_zero_eq_constantCoeff_apply]

noncomputable def derivationOfTaylor {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f) (i : σ) :
    Derivation k K K where
  toFun f := coeff (Finsupp.single i 1) (τ f)
  map_add' f g := by simp only [map_add]
  map_smul' c f := by simp only [map_smul, LinearMap.map_smul_of_tower, RingHom.id_apply]
  map_one_eq_zero' := by
    classical
    simp [coeff_one]
  leibniz' f g := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, coeff_single_mul, h0, smul_eq_mul]
    ring

theorem taylorDerivation_apply {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f) (i : σ) (f : K) :
    derivationOfTaylor τ h0 i f = coeff (Finsupp.single i 1) (τ f) := rfl

end
end Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties
