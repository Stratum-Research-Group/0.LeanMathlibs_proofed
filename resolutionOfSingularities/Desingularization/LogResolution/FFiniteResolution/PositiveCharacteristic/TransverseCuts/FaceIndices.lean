import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ParameterCoordinates
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

open IsLocalRing
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def faceIndices {r c : ℕ} (A : Finset (Fin r)) (B : Finset (Fin c)) : Finset (Fin (r + c)) :=
  A.map (Fin.castAddEmb c) ∪ B.map (Fin.natAddEmb r)

theorem card_faceIndices {r c : ℕ} (A : Finset (Fin r)) (B : Finset (Fin c)) :
    (faceIndices A B).card = A.card + B.card := by
  rw [faceIndices, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply] at hx hy
  obtain ⟨i, -, rfl⟩ := hx
  obtain ⟨l, -, hl⟩ := hy
  have := congrArg Fin.val hl
  simp at this
  omega

theorem castAdd_mem_faceIndices_iff {r c : ℕ} (A : Finset (Fin r)) (B : Finset (Fin c)) (i : Fin r) :
    Fin.castAdd c i ∈ faceIndices A B ↔ i ∈ A := by
  simp only [faceIndices, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  constructor
  · rintro (⟨j, hj, h⟩ | ⟨l, -, h⟩)
    · rwa [Fin.castAdd_inj.1 h] at hj
    · have := congrArg Fin.val h
      simp at this
      omega
  · intro h
    exact Or.inl ⟨i, h, rfl⟩

theorem natAdd_mem_faceIndices_iff {r c : ℕ} (A : Finset (Fin r)) (B : Finset (Fin c)) (l : Fin c) :
    Fin.natAdd r l ∈ faceIndices A B ↔ l ∈ B := by
  simp only [faceIndices, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  constructor
  · rintro (⟨j, -, h⟩ | ⟨j, hj, h⟩)
    · have := congrArg Fin.val h
      simp at this
      omega
    · rwa [(Fin.natAdd_inj _).1 h] at hj
  · intro h
    exact Or.inr ⟨l, h, rfl⟩

theorem image_parameterCoords_faceIndices {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hC : IsSimpleNormalCrossings C)
    (A : Finset (Fin C.r)) (B : Finset (Fin C.c)) :
    ((↑) : R → K) '' (parameterCoords C hC '' (faceIndices A B : Set (Fin (C.r + C.c)))) =
      (fun i => (C.e i : K)) '' (A : Set (Fin C.r)) ∪ C.y '' (B : Set (Fin C.c)) := by
  rw [Set.image_image]
  have hz : ∀ m, ((parameterCoords C hC m : R) : K) = Fin.append (fun i => (C.e i : K)) C.y m :=
    fun m => congrFun (coe_comp_parameterCoords C hC) m
  simp only [hz]
  ext f
  simp only [Set.mem_image, Finset.mem_coe, Set.mem_union]
  constructor
  · rintro ⟨m, hm, rfl⟩
    induction m using Fin.addCases with
    | left i =>
      exact Or.inl ⟨i, (castAdd_mem_faceIndices_iff A B i).1 hm,
        (Fin.append_left (fun i => (C.e i : K)) C.y i).symm⟩
    | right l =>
      exact Or.inr ⟨l, (natAdd_mem_faceIndices_iff A B l).1 hm,
        (Fin.append_right (fun i => (C.e i : K)) C.y l).symm⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨l, hl, rfl⟩)
    · exact ⟨_, (castAdd_mem_faceIndices_iff A B i).2 hi, Fin.append_left (fun i => (C.e i : K)) C.y i⟩
    · exact ⟨_, (natAdd_mem_faceIndices_iff A B l).2 hl, Fin.append_right (fun i => (C.e i : K)) C.y l⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
