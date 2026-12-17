import Mathlib

namespace Foliation.Curves.LocalToGlobal

open Polynomial

theorem kummer_finiteDimensional_isGalois {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E] {ι : Type*} [Fintype ι]
    {m : ℕ} (hm : 0 < m) (ζ : E) (hζ : IsPrimitiveRoot ζ m) (x : ι → E) (g : ι → K)
    (hx : ∀ i, x i ^ m = algebraMap K E (g i))
    (hgen : IntermediateField.adjoin K (insert ζ (Set.range x)) = ⊤) :
    FiniteDimensional K E ∧ IsGalois K E := by
  classical
  let p : K[X] := (X ^ m - C 1) * ∏ i, (X ^ m - C (g i))
  have hq : ∀ c : K, X ^ m - C c ≠ 0 := fun c => X_pow_sub_C_ne_zero hm c
  have hp0 : p ≠ 0 := mul_ne_zero (hq 1) (Finset.prod_ne_zero_iff.2 fun i _ => hq (g i))
  have hsplit : (p.map (algebraMap K E)).Splits := by
    simp only [p, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    refine Splits.mul ?_ (Splits.prod fun i _ => ?_)
    · exact X_pow_sub_C_splits_of_isPrimitiveRoot hζ (α := 1) (by rw [one_pow, _root_.map_one])
    · exact X_pow_sub_C_splits_of_isPrimitiveRoot hζ (hx i)
  have hroot : ∀ z : E, (∃ c : K, z ^ m = algebraMap K E c ∧ (c = 1 ∨ ∃ i, c = g i)) → z ∈ p.rootSet E := by
    rintro z ⟨c, hz, hc⟩
    rw [mem_rootSet]
    refine ⟨hp0, ?_⟩
    simp only [p, _root_.map_mul, _root_.map_prod, _root_.map_sub, _root_.map_pow, aeval_X, aeval_C]
    rcases hc with rfl | ⟨i, rfl⟩
    · rw [hz, sub_self, zero_mul]
    · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, sub_self]), mul_zero]
  have hadj : IntermediateField.adjoin K (p.rootSet E) = ⊤ := by
    rw [eq_top_iff, ← hgen]
    apply IntermediateField.adjoin.mono
    rintro z (rfl | ⟨i, rfl⟩)
    · exact hroot z ⟨1, by rw [hζ.pow_eq_one, _root_.map_one], Or.inl rfl⟩
    · exact hroot (x i) ⟨g i, hx i, Or.inr ⟨i, rfl⟩⟩
  haveI hS : p.IsSplittingField K E := isSplittingField_iff_intermediateField.2 ⟨hsplit, hadj⟩
  have : FiniteDimensional K E := IsSplittingField.finiteDimensional E p
  have : Normal K E := Normal.of_isSplittingField p
  refine ⟨inferInstance, ?_⟩
  exact isGalois_iff.2 ⟨inferInstance, inferInstance⟩

end Foliation.Curves.LocalToGlobal
