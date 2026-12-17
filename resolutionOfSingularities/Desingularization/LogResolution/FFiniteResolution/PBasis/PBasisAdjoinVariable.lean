import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
namespace Desingularization.LogResolution.PBasisDegree.PDegree

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Polynomial Finset

variable (p : ℕ) [hp : Fact p.Prime]

noncomputable def xConsC {K : Type*} [Field K] {ι : Type} (t : ι → K) : Option ι → Polynomial K :=
  fun o => o.elim Polynomial.X (fun i => Polynomial.C (t i))

section
variable {K : Type*} [Field K] [CharP K p] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → K)

omit [CharP K p] in
theorem pMonomial_xConsC (J : Option ι → Fin p) :
    pMonomial p (xConsC t) J = X ^ (J none : ℕ) * C (pMonomial p t (fun i => J (some i))) := by
  unfold pMonomial
  rw [Fintype.prod_option]
  simp [xConsC, map_prod, map_pow]

theorem C_mem_pCombinations_xConsC (h : ∀ f, f ∈ pCombinations p t) (c : K) : C c ∈ pCombinations p (xConsC t) := by
  obtain ⟨a, rfl⟩ := h c
  rw [map_sum]
  refine sum_mem_pCombinations p _ _ _ fun I _ => ?_
  rw [map_mul, map_pow]
  refine mul_mem_pCombinations p _ ?_ (pow_mem_pCombinations p _ _)
  show _ ∈ pCombinationSubring p (xConsC t)
  unfold pMonomial
  simp only [map_prod, map_pow]
  exact Subring.prod_mem _ fun i _ => Subring.pow_mem _ (apply_mem_pCombinations p (xConsC t) (some i)) _

theorem coeff_X_pow_mul_expand (r r0 m : ℕ) (hr : r < p) (hr0 : r0 < p) (H : K[X]) :
    AddMonoidAlgebra.coeff (X ^ r * expand K p H) (p * m + r0) = if r = r0 then AddMonoidAlgebra.coeff H m else 0 := by
  rw [coeff_X_pow_mul', coeff_expand hp.out.pos]
  by_cases hrr : r = r0
  · subst hrr
    simp [Nat.mul_div_cancel_left _ hp.out.pos]
  · rw [if_neg hrr]
    split_ifs with h1 h2
    · exfalso
      obtain ⟨k, hk⟩ := h2
      have e1 : p * m + r0 = p * k + r := by omega
      have := congrArg (· % p) e1
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr0] at this
      exact hrr this.symm
    · rfl
    · rfl

theorem isPBasis_xConsC (h : IsPBasis p t) : IsPBasis p (xConsC t) := by
  rw [isPBasis_iff] at h ⊢
  obtain ⟨hs, hi⟩ := h
  refine ⟨fun f => ?_, ?_⟩
  · induction f using Polynomial.induction_on with
    | C a => exact C_mem_pCombinations_xConsC p t hs a
    | add f g hf hg => exact add_mem_pCombinations p _ hf hg
    | monomial n a _ =>
      refine mul_mem_pCombinations p _ (C_mem_pCombinations_xConsC p t hs a) ?_
      exact Subring.pow_mem (pCombinationSubring p (xConsC t)) (apply_mem_pCombinations p (xConsC t) none) _
  · intro a ha
    have hterm : ∀ J, pMonomial p (xConsC t) J * a J ^ p =
        X ^ (J none : ℕ) * expand K p (C (pMonomial p t (fun i => J (some i))) * map (frobenius K p) (a J)) := by
      intro J
      rw [pMonomial_xConsC, ← map_frobenius_expand p (a J), map_mul, expand_C, ← map_expand]
      ring
    have hcoef : ∀ (r0 : Fin p) (m : ℕ) (I : ι → Fin p),
        AddMonoidAlgebra.coeff (a (Equiv.piOptionEquivProd.symm (r0, I))) m = 0 := by
      intro r0 m
      have h0 := congrArg (fun f => AddMonoidAlgebra.coeff f (p * m + r0)) ha
      simp only [finsetSum_coeff, coeff_zero, hterm] at h0
      rw [Finset.sum_congr rfl (fun J _ => coeff_X_pow_mul_expand p _ _ m (J none).isLt r0.isLt _)] at h0
      simp only [coeff_C_mul, coeff_map, frobenius_def, Fin.val_inj] at h0
      rw [← Equiv.sum_comp Equiv.piOptionEquivProd.symm, Fintype.sum_prod_type, Finset.sum_comm] at h0
      have hs1 : ∀ (r : Fin p) (I : ι → Fin p), (Equiv.piOptionEquivProd.symm (r, I) : Option ι → Fin p) none = r :=
        fun _ _ => rfl
      have hs2 : ∀ (r : Fin p) (I : ι → Fin p),
          (fun i => (Equiv.piOptionEquivProd.symm (r, I) : Option ι → Fin p) (some i)) = I := fun _ _ => rfl
      simp only [hs1, hs2, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h0
      exact hi _ h0
    intro J
    ext m
    have := hcoef (J none) m (fun i => J (some i))
    rw [show (J none, fun i => J (some i)) = Equiv.piOptionEquivProd J from rfl, Equiv.symm_apply_apply] at this
    simpa using this
end

end Desingularization.LogResolution.PBasisDegree.PDegree
