import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ZpowMonomials
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

open MvPowerSeries
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem radicalIn_spanIn (R : Subalgebra k K) (S : Set K) : radicalIn R (spanIn R S) = radicalIn R S := by
  simp only [radicalIn, spanIn, Submodule.span_eq]

theorem range_finAppend {α : Type u} {m n : ℕ} (a : Fin m → α) (b : Fin n → α) :
    Set.range (Fin.append a b) = Set.range a ∪ Set.range b := by
  ext x; constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left j => exact Or.inl ⟨j, (Fin.append_left a b j).symm⟩
    | right j => exact Or.inr ⟨j, (Fin.append_right a b j).symm⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd n j, Fin.append_left a b j⟩
    · exact ⟨Fin.natAdd m j, Fin.append_right a b j⟩

noncomputable def toFreeCoord {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hC : IsSimpleNormalCrossings C) :
    LogCoordinates R (spanIn R {1}) where
  r := 0
  c := C.r + C.c
  d := C.d
  e := fun i => i.elim0
  Q := ⊤
  y := Fin.append (fun i => (C.e i : K)) C.y
  W := C.W
  fg := (AddSubmonoid.fg_iff _).2 ⟨∅, by
    rw [AddSubmonoid.closure_empty]
    exact Subsingleton.elim _ _, Set.finite_empty⟩
  sat := fun _ _ _ _ => AddSubmonoid.mem_top _
  gen := by
    ext a
    simp only [AddSubgroup.mem_top, iff_true]
    rw [Subsingleton.elim a 0]; exact zero_mem _
  maxl := by
    rw [nonUnitsIn_eq_spanIn_baseUnits_freeParams C hC, range_finAppend]
    congr 1
    ext f
    simp only [Set.mem_union, Set.mem_setOf_eq, AddSubmonoid.mem_top, true_and]
    constructor
    · intro h; exact Or.inr h
    · rintro (⟨a, ha, -⟩ | h)
      · exact absurd (Subsingleton.elim a 0) ha
      · exact h
  res := C.res
  dim := by
    have h : 0 + (C.r + C.c) + C.d = C.r + C.c + C.d := by omega
    rw [h]; exact C.dim
  bdry := ⟨0, AddSubmonoid.mem_top _, fun _ _ => ⟨0, AddSubmonoid.mem_top _⟩, by
    rw [radicalIn_spanIn]; simp⟩

theorem toFreeCoord_numMonomials {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hC : IsSimpleNormalCrossings C) : (toFreeCoord C hC).r = 0 := rfl
theorem toFreeCoord_freeParams {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hC : IsSimpleNormalCrossings C) :
    (toFreeCoord C hC).y = Fin.append (fun i => (C.e i : K)) C.y := rfl
theorem toFreeCoord_residueBasisLift {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hC : IsSimpleNormalCrossings C) : (toFreeCoord C hC).W = C.W := rfl

theorem coeff_single_one_mul {σ : Type} (F G : MvPowerSeries σ K) (i : σ) :
    coeff (Finsupp.single i 1) (F * G) =
      constantCoeff F * coeff (Finsupp.single i 1) G + coeff (Finsupp.single i 1) F * constantCoeff G := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ, coeff_zero_eq_constantCoeff_apply]

noncomputable def derivationOfExpansion {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f) (i : σ) :
    Derivation (Desingularization.LogResolution.primeSubfield k) K K where
  toFun f := coeff (Finsupp.single i 1) (τ f)
  map_add' f g := by simp only [map_add]
  map_smul' c f := by
    show coeff (Finsupp.single i 1) (τ (c • f)) = c • coeff (Finsupp.single i 1) (τ f)
    rw [map_smul]
    first
      | rfl
      | exact MvPowerSeries.coeff_smul _ _ _
      | (rw [Algebra.smul_def, Algebra.smul_def, MvPowerSeries.algebraMap_apply]; simp [MvPowerSeries.coeff_C_mul])
  map_one_eq_zero' := by
    classical
    simp [coeff_one]
  leibniz' f g := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, coeff_single_one_mul, h0, smul_eq_mul]
    ring

theorem derivationOfExpansion_apply {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f) (i : σ) (f : K) :
    derivationOfExpansion τ h0 i f = coeff (Finsupp.single i 1) (τ f) := rfl

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
