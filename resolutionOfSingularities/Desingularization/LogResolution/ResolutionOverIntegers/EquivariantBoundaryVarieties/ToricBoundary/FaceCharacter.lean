import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialMaximalIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {r : ℕ} {R1 : Subalgebra k K} (I : Ideal R1)
  (e : Fin r → Kˣ) {F' : Set (Fin r → ℤ)} {dd : ℕ} (κ : Submodule.span ℤ F' →ₗ[ℤ] (Fin dd → ℤ))
  (sec : (Fin dd → ℤ) →ₗ[ℤ] Submodule.span ℤ F')
  (hmem : ∀ g : Submodule.span ℤ F', unitMonomial e ((g : Fin r → ℤ) - (sec (κ g) : Fin r → ℤ)) ∈ R1)

def toSpan {x : Fin r → ℤ} (h : x ∈ F') : Submodule.span ℤ F' := ⟨x, Submodule.subset_span h⟩

noncomputable def unitResidue (g : Submodule.span ℤ F') : R1 ⧸ I :=
  Ideal.Quotient.mk I ⟨unitMonomial e ((g : Fin r → ℤ) - (sec (κ g) : Fin r → ℤ)), hmem g⟩

theorem spanCharacter_add (g g' : Submodule.span ℤ F') :
    unitResidue I e κ sec hmem (g + g') = unitResidue I e κ sec hmem g * unitResidue I e κ sec hmem g' := by
  unfold unitResidue
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  simp only [Submodule.coe_add, map_add, Subalgebra.coe_mul]
  rw [← unitMonomial_add]; congr 1; abel

theorem spanCharacter_zero : unitResidue I e κ sec hmem 0 = 1 := by
  unfold unitResidue
  rw [← map_one (Ideal.Quotient.mk I)]
  congr 1
  apply Subtype.ext
  simp [unitMonomial_zero]

noncomputable def faceCharacter (x : Fin r → ℤ) : AddMonoidAlgebra (R1 ⧸ I) (Fin dd → ℤ) := by
  classical
  exact if h : x ∈ F' then AddMonoidAlgebra.single (κ (toSpan h)) (unitResidue I e κ sec hmem (toSpan h)) else 0

theorem faceCharacter_of_mem {x : Fin r → ℤ} (h : x ∈ F') :
    faceCharacter I e κ sec hmem x = AddMonoidAlgebra.single (κ (toSpan h)) (unitResidue I e κ sec hmem (toSpan h)) := by
  simp [faceCharacter, h]

theorem faceCharacter_of_not_mem {x : Fin r → ℤ} (h : x ∉ F') : faceCharacter I e κ sec hmem x = 0 := by
  simp [faceCharacter, h]

variable {Q' : AddSubmonoid (Fin r → ℤ)} (hF : IsFace Q' F')

noncomputable def faceCharacterHom : Multiplicative Q' →* AddMonoidAlgebra (R1 ⧸ I) (Fin dd → ℤ) where
  toFun x := faceCharacter I e κ sec hmem ((Multiplicative.toAdd x : Q') : Fin r → ℤ)
  map_one' := by
    simp only [toAdd_one, ZeroMemClass.coe_zero]
    rw [faceCharacter_of_mem I e κ sec hmem hF.zero]
    have h0 : (toSpan hF.zero : Submodule.span ℤ F') = 0 := rfl
    rw [h0, map_zero, spanCharacter_zero, AddMonoidAlgebra.one_def]
  map_mul' x y := by
    simp only [toAdd_mul, AddMemClass.coe_add]
    set a : Fin r → ℤ := ((Multiplicative.toAdd x : Q') : Fin r → ℤ)
    set b : Fin r → ℤ := ((Multiplicative.toAdd y : Q') : Fin r → ℤ)
    have ha : a ∈ Q' := (Multiplicative.toAdd x).2
    have hb : b ∈ Q' := (Multiplicative.toAdd y).2
    by_cases hab : a + b ∈ F'
    · obtain ⟨haF, hbF⟩ := (hF.add a ha b hb).1 hab
      rw [faceCharacter_of_mem I e κ sec hmem hab, faceCharacter_of_mem I e κ sec hmem haF, faceCharacter_of_mem I e κ sec hmem hbF,
        AddMonoidAlgebra.single_mul_single]
      have hg : (toSpan hab : Submodule.span ℤ F') = toSpan haF + toSpan hbF := rfl
      rw [hg, map_add, spanCharacter_add]
    · rw [faceCharacter_of_not_mem I e κ sec hmem hab]
      by_cases haF : a ∈ F'
      · have hbF : b ∉ F' := fun hbF => hab ((hF.add a ha b hb).2 ⟨haF, hbF⟩)
        rw [faceCharacter_of_not_mem I e κ sec hmem hbF, mul_zero]
      · rw [faceCharacter_of_not_mem I e κ sec hmem haF, zero_mul]

noncomputable def constantMap {A : Subalgebra k K} (hAR : A ≤ R1) : A →+* AddMonoidAlgebra (R1 ⧸ I) (Fin dd → ℤ) :=
  AddMonoidAlgebra.singleZeroRingHom.comp ((Ideal.Quotient.mk I).comp (Subalgebra.inclusion hAR).toRingHom)

theorem quotientSingleHom_apply {A : Subalgebra k K} (hAR : A ≤ R1) (a : A) :
    constantMap (dd := dd) I hAR a = AddMonoidAlgebra.single 0 (Ideal.Quotient.mk I (Subalgebra.inclusion hAR a)) := rfl

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace
