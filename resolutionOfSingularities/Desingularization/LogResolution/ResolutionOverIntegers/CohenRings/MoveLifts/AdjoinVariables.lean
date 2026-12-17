import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ProductChartsOfBoundaryVariety
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecPropertiesHold
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.GradedChartLocalization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.VarietyProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheaf
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SpanInComapMap
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras MvPolynomial

universe u

variable {k Kb K : Type u} [Field k] [Field Kb] [Algebra k Kb] [Field K] [Algebra k K] {N : ℕ}

noncomputable def evalVars (ι : Kb →ₐ[k] K) (β : Fin N → K) : MvPolynomial (Fin N) Kb →+* K :=
  eval₂Hom ι.toRingHom β

theorem evalVars_apply (ι : Kb →ₐ[k] K) (β : Fin N → K) (P : MvPolynomial (Fin N) Kb) :
    evalVars ι β P = aeval β (MvPolynomial.map ι.toRingHom P) := by
  rw [evalVars, coe_eval₂Hom, aeval_def, eval₂_map]
  rfl

@[simp] theorem evalVars_C (ι : Kb →ₐ[k] K) (β : Fin N → K) (a : Kb) : evalVars ι β (C a) = ι a := by
  simp [evalVars]

@[simp] theorem evalVars_X (ι : Kb →ₐ[k] K) (β : Fin N → K) (b : Fin N) : evalVars ι β (X b) = β b := by
  simp [evalVars]

noncomputable def toFieldRange (ι : Kb →ₐ[k] K) : Kb →+* ι.fieldRange :=
  { toFun := fun x => ⟨ι x, x, rfl⟩
    map_one' := by ext; simp
    map_mul' := by intro x y; ext; simp
    map_zero' := by ext; simp
    map_add' := by intro x y; ext; simp }

theorem evalVars_injective (ι : Kb →ₐ[k] K) (β : Fin N → K) (hind : AlgebraicIndependent ι.fieldRange β) :
    Function.Injective (evalVars ι β) := by
  have h1 : ∀ P, evalVars ι β P = aeval β (MvPolynomial.map (toFieldRange ι) P) := by
    intro P
    rw [evalVars, coe_eval₂Hom, aeval_def, eval₂_map]
    rfl
  intro P Q hPQ
  rw [h1, h1] at hPQ
  have h2 := hind hPQ
  exact MvPolynomial.map_injective _ (toFieldRange ι).injective h2

noncomputable def evalOfSubalgebraCoeffs (ι : Kb →ₐ[k] K) (β : Fin N → K) (A : Subalgebra k Kb) : MvPolynomial (Fin N) A →+* K :=
  (evalVars ι β).comp (MvPolynomial.map A.val.toRingHom)

theorem evalOfSubalgebraCoeffs_injective (ι : Kb →ₐ[k] K) (β : Fin N → K) (hind : AlgebraicIndependent ι.fieldRange β)
    (A : Subalgebra k Kb) : Function.Injective (evalOfSubalgebraCoeffs ι β A) :=
  (evalVars_injective ι β hind).comp (MvPolynomial.map_injective _ Subtype.val_injective)

@[simp] theorem evalOfSubalgebraCoeffs_C (ι : Kb →ₐ[k] K) (β : Fin N → K) (A : Subalgebra k Kb) (a : A) : evalOfSubalgebraCoeffs ι β A (C a) = ι a := by
  simp [evalOfSubalgebraCoeffs]

@[simp] theorem evalOfSubalgebraCoeffs_X (ι : Kb →ₐ[k] K) (β : Fin N → K) (A : Subalgebra k Kb) (b : Fin N) :
    evalOfSubalgebraCoeffs ι β A (X b) = β b := by
  simp [evalOfSubalgebraCoeffs]

def adjoinVars (ι : Kb →ₐ[k] K) (β : Fin N → K) (A : Subalgebra k Kb) : Subalgebra k K :=
  Algebra.adjoin k ((ι '' (A : Set Kb)) ∪ Set.range β)

theorem mem_adjoinVars (ι : Kb →ₐ[k] K) (β : Fin N → K) (A : Subalgebra k Kb) (x : K) :
    x ∈ adjoinVars ι β A ↔ ∃ Q : MvPolynomial (Fin N) A, evalOfSubalgebraCoeffs ι β A Q = x := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨a, ha, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨C ⟨a, ha⟩, by simp⟩
      · exact ⟨X b, by simp⟩
    | algebraMap r => exact ⟨C (algebraMap k A r), by simp [evalOfSubalgebraCoeffs]⟩
    | add x y _ _ hx hy =>
      obtain ⟨P, rfl⟩ := hx
      obtain ⟨Q, rfl⟩ := hy
      exact ⟨P + Q, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨P, rfl⟩ := hx
      obtain ⟨Q, rfl⟩ := hy
      exact ⟨P * Q, map_mul _ _ _⟩
  · rintro ⟨Q, rfl⟩
    induction Q using MvPolynomial.induction_on with
    | C a => rw [evalOfSubalgebraCoeffs_C]; exact Algebra.subset_adjoin (Or.inl ⟨a, a.2, rfl⟩)
    | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
    | mul_X P b hP =>
      rw [map_mul, evalOfSubalgebraCoeffs_X]
      exact mul_mem hP (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))

def fractionField (T : Subalgebra k K) : IntermediateField k K :=
  { carrier := {x | ∃ a ∈ T, ∃ b ∈ T, b ≠ 0 ∧ x = a / b}
    mul_mem' := by
      rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
      exact ⟨a * c, T.mul_mem ha hc, b * d, T.mul_mem hb hd, mul_ne_zero hb0 hd0, by rw [div_mul_div_comm]⟩
    one_mem' := ⟨1, T.one_mem, 1, T.one_mem, one_ne_zero, by simp⟩
    add_mem' := by
      rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
      exact ⟨a * d + b * c, T.add_mem (T.mul_mem ha hd) (T.mul_mem hb hc), b * d, T.mul_mem hb hd,
        mul_ne_zero hb0 hd0, by rw [div_add_div _ _ hb0 hd0]⟩
    zero_mem' := ⟨0, T.zero_mem, 1, T.one_mem, one_ne_zero, by simp⟩
    algebraMap_mem' := fun r => ⟨algebraMap k K r, T.algebraMap_mem r, 1, T.one_mem, one_ne_zero, by simp⟩
    inv_mem' := by
      rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
      by_cases ha0 : a = 0
      · exact ⟨0, T.zero_mem, 1, T.one_mem, one_ne_zero, by simp [ha0]⟩
      · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩ }

theorem isFractionSubalgebra_adjoinVars (ι : Kb →ₐ[k] K) (β : Fin N → K) (A : Subalgebra k Kb)
    (hgen : IntermediateField.adjoin k (Set.range ι ∪ Set.range β) = ⊤) (hA : IsFractionSubalgebra A) : IsFractionSubalgebra (adjoinVars ι β A) := by
  have hle : IntermediateField.adjoin k (Set.range ι ∪ Set.range β) ≤ fractionField (adjoinVars ι β A) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨y, rfl⟩ | ⟨b, rfl⟩)
    · obtain ⟨a, ha, c, hc, hc0, rfl⟩ := hA y
      refine ⟨ι a, Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩), ι c, Algebra.subset_adjoin (Or.inl ⟨c, hc, rfl⟩),
        by simpa using hc0, by simp⟩
    · exact ⟨β b, Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩), 1, one_mem _, one_ne_zero, by simp⟩
  intro x
  have hx : x ∈ fractionField (adjoinVars ι β A) := hle (hgen ▸ IntermediateField.mem_top)
  exact hx

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart
