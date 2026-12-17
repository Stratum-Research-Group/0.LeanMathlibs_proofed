import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GradedPieceMonomials
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K')

noncomputable def monomialValue (e : Fin l → ℤ) : K' := ∏ i, X'.v i ^ e i

theorem monomialValue_ne_zero (e : Fin l → ℤ) : monomialValue X' e ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (X'.indep.ne_zero i)

theorem monomialValue_add (e e' : Fin l → ℤ) : monomialValue X' (e + e') = monomialValue X' e * monomialValue X' e' := by
  simp only [monomialValue, Pi.add_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (X'.indep.ne_zero i) _ _

theorem monomialValue_zero : monomialValue X' 0 = 1 := by simp [monomialValue]

theorem monomialValue_nsmul (n : ℕ) (e : Fin l → ℤ) : monomialValue X' (n • e) = monomialValue X' e ^ n := by
  induction n with
  | zero => simp [monomialValue_zero]
  | succ n ih => rw [succ_nsmul, monomialValue_add, ih, pow_succ]

theorem monomialValue_mem_piece (e : Fin l → ℤ) : monomialValue X' e ∈ X'.F.G.pc e := GradedPieceMonomials.prod_zpow_mem_piece X'.F.G X'.v X'.degv e

noncomputable def monomialHom : Multiplicative (Fin l → ℤ) →* K' where
  toFun e := monomialValue X' (Multiplicative.toAdd e)
  map_one' := monomialValue_zero X'
  map_mul' _ _ := monomialValue_add X' _ _

noncomputable def laurentEval : AddMonoidAlgebra K (Fin l → ℤ) →ₐ[K] K' :=
  AddMonoidAlgebra.lift K K' (Fin l → ℤ) (monomialHom X')

theorem laurentEval_single (e : Fin l → ℤ) (a : K) :
    laurentEval X' (AddMonoidAlgebra.single e a) = algebraMap K K' a * monomialValue X' e := by
  rw [laurentEval, AddMonoidAlgebra.lift_single, Algebra.smul_def]; rfl

theorem laurentEval_apply (f : AddMonoidAlgebra K (Fin l → ℤ)) :
    laurentEval X' f = f.coeff.sum fun e a => algebraMap K K' a * monomialValue X' e := by
  rw [laurentEval, AddMonoidAlgebra.lift_apply']; rfl

theorem eq_zero_of_laurentEval_eq_zero {f : AddMonoidAlgebra K (Fin l → ℤ)} (h : laurentEval X' f = 0) : f = 0 := by
  rw [laurentEval_apply, Finsupp.sum] at h
  have hz := GradedPieceMonomials.eq_zero_of_sum_eq_zero_of_mem_piece X'.F.G f.coeff.support id (Set.injOn_id _)
    (fun e => algebraMap K K' (f.coeff e) * monomialValue X' e)
    (fun e _ => by simpa using X'.F.G.mul _ _ _ _ (X'.deg0 (f.coeff e)) (monomialValue_mem_piece X' e)) h
  rw [← AddMonoidAlgebra.coeff_eq_zero]
  ext e
  by_contra hne
  have h1 := hz e (Finsupp.mem_support_iff.2 hne)
  rw [mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact hne ((map_eq_zero_iff _ (algebraMap K K').injective).1 h1)
  · exact monomialValue_ne_zero X' e h1

theorem laurentEval_injective : Function.Injective (laurentEval X') := fun f g h =>
  sub_eq_zero.1 (eq_zero_of_laurentEval_eq_zero X' (by rw [map_sub, h, sub_self]))

def laurentValues (L : Subalgebra k K) : Subalgebra k K' where
  carrier := {y | ∃ f : AddMonoidAlgebra K (Fin l → ℤ), (∀ e, f.coeff e ∈ L) ∧ laurentEval X' f = y}
  mul_mem' := by
    classical
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f * g, fun e => ?_, map_mul _ _ _⟩
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    exact sum_mem fun a _ => sum_mem fun b _ => by
      split_ifs
      · exact mul_mem (hf a) (hg b)
      · exact zero_mem _
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, fun e => by rw [AddMonoidAlgebra.coeff_add]; exact add_mem (hf e) (hg e), map_add _ _ _⟩
  algebraMap_mem' c := by
    classical
    refine ⟨AddMonoidAlgebra.single 0 (algebraMap k K c), fun e => ?_, ?_⟩
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact L.algebraMap_mem c
      · exact zero_mem _
    · rw [laurentEval_single, monomialValue_zero, mul_one, ← IsScalarTower.algebraMap_apply]

theorem algebraMap_mul_monomialValue_mem_laurentValues (L : Subalgebra k K) {a : K} (ha : a ∈ L) (e : Fin l → ℤ) :
    algebraMap K K' a * monomialValue X' e ∈ laurentValues X' L := by
  classical
  refine ⟨AddMonoidAlgebra.single e a, fun e' => ?_, laurentEval_single X' e a⟩
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · exact ha
  · exact zero_mem _

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues
