import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.ToroidalZariskiCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NonnegOrthant.LogCoordinateCone
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

section
variable {n : ℕ} (xs : Finset (Fin n))

noncomputable def logCoord (j : Fin xs.card) : Fin n := (xs.equivFin.symm j : Fin n)

theorem logCoord_mem (j : Fin xs.card) : logCoord xs j ∈ xs := (xs.equivFin.symm j).2

theorem logCoord_injective : Function.Injective (logCoord xs) := fun a b h =>
  xs.equivFin.symm.injective (Subtype.ext h)

theorem logCoord_equivFin_apply {i : Fin n} (hi : i ∈ xs) : logCoord xs (xs.equivFin ⟨i, hi⟩) = i := by
  simp [logCoord]

def IsSupportedOnLogCoords (z : (Fin n → ℤ) × ℤ) : Prop := ∀ i, i ∉ xs → z.1 i = 0

noncomputable def restrictExponent : ((Fin n → ℤ) × ℤ) →+ (Fin (xs.card + 1) → ℤ) where
  toFun z := Fin.append (fun j => z.1 (logCoord xs j)) (fun _ => z.2)
  map_zero' := by
    funext j; refine Fin.addCases (fun a => ?_) (fun a => ?_) j <;> simp
  map_add' a b := by
    funext j; refine Fin.addCases (fun c => ?_) (fun c => ?_) j <;> simp

theorem restrictExponent_castAdd (z : (Fin n → ℤ) × ℤ) (j : Fin xs.card) :
    restrictExponent xs z (Fin.castAdd 1 j) = z.1 (logCoord xs j) := by
  simp [restrictExponent]

theorem restrictExponent_natAdd (z : (Fin n → ℤ) × ℤ) (j : Fin 1) :
    restrictExponent xs z (Fin.natAdd xs.card j) = z.2 := by
  simp [restrictExponent]

theorem isSupportedOnLogCoords_add {z z' : (Fin n → ℤ) × ℤ} (h : IsSupportedOnLogCoords xs z) (h' : IsSupportedOnLogCoords xs z') :
    IsSupportedOnLogCoords xs (z + z') := fun i hi => by
  simp [h i hi, h' i hi]

theorem isSupportedOnLogCoords_smul {z : (Fin n → ℤ) × ℤ} (m : ℤ) (h : IsSupportedOnLogCoords xs z) : IsSupportedOnLogCoords xs (m • z) :=
  fun i hi => by
  simp [h i hi]

theorem isSupportedOnLogCoords_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ℤ) × ℤ)
    (h : ∀ i ∈ s, IsSupportedOnLogCoords xs (f i)) :
    IsSupportedOnLogCoords xs (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro i _; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isSupportedOnLogCoords_add xs (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem eq_of_restrictExponent_eq {z z' : (Fin n → ℤ) × ℤ} (h : IsSupportedOnLogCoords xs z) (h' : IsSupportedOnLogCoords xs z')
    (he : restrictExponent xs z = restrictExponent xs z') : z = z' := by
  ext i
  · by_cases hi : i ∈ xs
    · have := congrFun he (Fin.castAdd 1 (xs.equivFin ⟨i, hi⟩))
      rwa [restrictExponent_castAdd, restrictExponent_castAdd, logCoord_equivFin_apply] at this
    · rw [h i hi, h' i hi]
  · have := congrFun he (Fin.natAdd xs.card 0)
    rwa [restrictExponent_natAdd, restrictExponent_natAdd] at this

noncomputable def extendExponent (y : Fin (xs.card + 1) → ℤ) : (Fin n → ℤ) × ℤ :=
  (fun i => if h : i ∈ xs then y (Fin.castAdd 1 (xs.equivFin ⟨i, h⟩)) else 0, y (Fin.natAdd xs.card 0))

theorem isSupportedOnLogCoords_extendExponent (y : Fin (xs.card + 1) → ℤ) : IsSupportedOnLogCoords xs (extendExponent xs y) := fun i hi => by
  simp [extendExponent, hi]

theorem restrictExponent_extendExponent (y : Fin (xs.card + 1) → ℤ) : restrictExponent xs (extendExponent xs y) = y := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · rw [restrictExponent_castAdd]
    simp only [extendExponent, logCoord_mem, dite_true]
    congr 2
    simp [logCoord]
  · rw [restrictExponent_natAdd]
    simp only [extendExponent]
    congr 1
    exact congrArg _ (Subsingleton.elim _ _)

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NonnegOrthant.LogCoordinateCone
