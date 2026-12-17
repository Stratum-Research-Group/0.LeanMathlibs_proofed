import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension LaurentPolynomial
universe u
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']

noncomputable def laurentEval (T : K'') (hT : T ≠ 0) : K'[T;T⁻¹] →+* K'' :=
  LaurentPolynomial.eval₂ (algebraMap K' K'') (Units.mk0 T hT)

theorem laurentEval_single (T : K'') (hT : T ≠ 0) (n : ℤ) (r : K') :
    laurentEval T hT (AddMonoidAlgebra.single n r) = algebraMap K' K'' r * T ^ n := by
  rw [single_eq_C_mul_T, laurentEval, eval₂_C_mul_T]
  simp

theorem laurentEval_injective (T : K'') (hT : T ≠ 0) (ht : Transcendental K' T) :
    Function.Injective (laurentEval (K' := K') T hT) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨n, f', hf'⟩ := exists_T_pow f
  have h1 : Polynomial.eval₂ (algebraMap K' K'') T f' = 0 := by
    have := congrArg (laurentEval T hT) hf'
    rw [map_mul, hf, zero_mul] at this
    rw [laurentEval, eval₂_toLaurent] at this
    simpa using this
  have h3 : f' = 0 := by
    by_contra hne
    exact ht ⟨f', hne, by rw [Polynomial.aeval_def]; exact h1⟩
  rw [h3, map_zero] at hf'
  have : f = f * LaurentPolynomial.T (n : ℤ) * LaurentPolynomial.T (-(n : ℤ)) := by
    rw [mul_assoc, ← T_add]; simp
  rw [this, ← hf', zero_mul]

theorem coeff_single_self (n : ℤ) (r : K') :
    (AddMonoidAlgebra.single n r : K'[T;T⁻¹]).coeff n = r := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

theorem coeff_single_of_ne {n m : ℤ} (h : m ≠ n) (r : K') :
    (AddMonoidAlgebra.single n r : K'[T;T⁻¹]).coeff m = 0 := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm h)]

theorem ne_zero_of_transcendental {T : K''} (ht : Transcendental K' T) : T ≠ 0 := by
  rintro rfl; exact ht (isAlgebraic_zero)

theorem eq_zero_of_sum_mul_zpow_eq_zero {T : K''} (ht : Transcendental K' T) (s : Finset ℤ) (g : ℤ → K')
    (h : ∑ l ∈ s, algebraMap K' K'' (g l) * T ^ l = 0) : ∀ l ∈ s, g l = 0 := by
  have hT := ne_zero_of_transcendental ht
  have h0 : (∑ l ∈ s, AddMonoidAlgebra.single l (g l) : K'[T;T⁻¹]) = 0 := by
    apply laurentEval_injective T hT ht
    rw [map_sum, map_zero]
    simp only [laurentEval_single]
    exact h
  intro l hl
  have := congrArg (fun φ : K'[T;T⁻¹] => φ.coeff l) h0
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply] at this
  rw [Finset.sum_eq_single l] at this
  · rwa [coeff_single_self] at this
  · intro b _ hb; exact coeff_single_of_ne (Ne.symm hb) _
  · intro hl'; exact absurd hl hl'

variable (T : K'') (E : Subalgebra k K'')

def weightSubmodule (l : ℤ) : Submodule k E where
  carrier := {x | HasWeight (K' := K') T l (x : K'')}
  add_mem' := by
    rintro a b ⟨g, hg⟩ ⟨g', hg'⟩
    exact ⟨g + g', by simp only [Subalgebra.coe_add, hg, hg', map_add]; ring⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c a ⟨g, hg⟩
    refine ⟨algebraMap k K' c * g, ?_⟩
    change (c • (a : K'')) = _
    rw [hg, Algebra.smul_def, IsScalarTower.algebraMap_apply k K' K'', map_mul]
    ring

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
