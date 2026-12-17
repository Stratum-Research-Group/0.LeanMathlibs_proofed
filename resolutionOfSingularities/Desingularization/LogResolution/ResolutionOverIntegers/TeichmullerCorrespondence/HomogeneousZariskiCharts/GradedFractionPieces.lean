import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.GradedSncFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable {kb : Type u} [Field kb] {D : Type u} [CommRing D] [IsDomain D] [Algebra kb D] {n : ℕ}
  (𝒟 : (Fin n → ℤ) → Submodule kb D) [GradedAlgebra 𝒟]

theorem mem_of_mem_of_eq {i i' : Fin n → ℤ} {a : D} (h : a ∈ 𝒟 i) (e : i = i') : a ∈ 𝒟 i' := by
  subst e
  exact h

theorem algebraMap_ne_zero {b : D} (hb : b ≠ 0) : algebraMap D (FractionRing D) b ≠ 0 := by
  intro h
  apply hb
  exact IsFractionRing.injective D (FractionRing D) (by simpa using h)

def pieceSet (l : Fin n → ℤ) : Set (FractionRing D) :=
  {x | ∃ m : Fin n → ℤ, ∃ a b : D, a ∈ 𝒟 (l + m) ∧ b ∈ 𝒟 m ∧ b ≠ 0 ∧
    x = algebraMap D (FractionRing D) a / algebraMap D (FractionRing D) b}

theorem zero_mem_pieceSet (l : Fin n → ℤ) : (0 : FractionRing D) ∈ pieceSet 𝒟 l :=
  ⟨0, 0, 1, Submodule.zero_mem _, SetLike.GradedOne.one_mem, one_ne_zero, by simp⟩

theorem add_mem_pieceSet {l : Fin n → ℤ} {x y : FractionRing D} (hx : x ∈ pieceSet 𝒟 l)
    (hy : y ∈ pieceSet 𝒟 l) :
    x + y ∈ pieceSet 𝒟 l := by
  obtain ⟨m, a, b, ha, hb, hb0, rfl⟩ := hx
  obtain ⟨m', a', b', ha', hb', hb0', rfl⟩ := hy
  refine ⟨m + m', a * b' + a' * b, b * b', Submodule.add_mem _ ?_ ?_,
    SetLike.GradedMul.mul_mem hb hb', mul_ne_zero hb0 hb0', ?_⟩
  · exact mem_of_mem_of_eq 𝒟 (SetLike.GradedMul.mul_mem ha hb') (by abel)
  · exact mem_of_mem_of_eq 𝒟 (SetLike.GradedMul.mul_mem ha' hb) (by abel)
  · have h1 := algebraMap_ne_zero hb0
    have h2 := algebraMap_ne_zero hb0'
    simp only [map_add, map_mul]
    field_simp

theorem smul_mem_pieceSet {l : Fin n → ℤ} (c : kb) {x : FractionRing D} (hx : x ∈ pieceSet 𝒟 l) :
    c • x ∈ pieceSet 𝒟 l := by
  obtain ⟨m, a, b, ha, hb, hb0, rfl⟩ := hx
  refine ⟨m, c • a, b, Submodule.smul_mem _ c ha, hb, hb0, ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, mul_div_assoc]

def piece (l : Fin n → ℤ) : Submodule kb (FractionRing D) where
  carrier := pieceSet 𝒟 l
  zero_mem' := zero_mem_pieceSet 𝒟 l
  add_mem' := add_mem_pieceSet 𝒟
  smul_mem' := smul_mem_pieceSet 𝒟

theorem algebraMap_mem_piece {l : Fin n → ℤ} {a : D} (ha : a ∈ 𝒟 l) :
    algebraMap D (FractionRing D) a ∈ piece 𝒟 l :=
  ⟨0, a, 1, by simpa using ha, SetLike.GradedOne.one_mem, one_ne_zero, by simp⟩

theorem one_mem_piece_zero : (1 : FractionRing D) ∈ piece 𝒟 0 := by
  simpa using algebraMap_mem_piece 𝒟 (l := 0) SetLike.GradedOne.one_mem

theorem mul_mem_piece_add (l l' : Fin n → ℤ) (x y : FractionRing D) (hx : x ∈ piece 𝒟 l) (hy : y ∈ piece 𝒟 l') :
    x * y ∈ piece 𝒟 (l + l') := by
  obtain ⟨m, a, b, ha, hb, hb0, rfl⟩ := hx
  obtain ⟨m', a', b', ha', hb', hb0', rfl⟩ := hy
  refine ⟨m + m', a * a', b * b', mem_of_mem_of_eq 𝒟 (SetLike.GradedMul.mul_mem ha ha') (by abel),
    SetLike.GradedMul.mul_mem hb hb', mul_ne_zero hb0 hb0', ?_⟩
  simp only [map_mul]
  rw [mul_div_mul_comm]

theorem inv_mem_piece_neg (l : Fin n → ℤ) (x : FractionRing D) (hx : x ∈ piece 𝒟 l) : x⁻¹ ∈ piece 𝒟 (-l) := by
  obtain ⟨m, a, b, ha, hb, hb0, rfl⟩ := hx
  by_cases ha0 : a = 0
  · subst ha0
    simpa using (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing.piece 𝒟 (-l)).zero_mem
  · exact ⟨l + m, b, a, mem_of_mem_of_eq 𝒟 hb (by abel), ha, ha0, by rw [inv_div]⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing
