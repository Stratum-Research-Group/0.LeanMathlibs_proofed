import Desingularization.LogResolution.ThickLocalUniformization.WeilRestrictionSolutions
import Desingularization.LogResolution.ThickLocalUniformization.MonicEquationOverFiniteFree
open MvPolynomial
open scoped TensorProduct

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

theorem GenericMatrixDifferential.isRoot_map_charpoly_lmul_iff (T E : Type u) {F : Type u} [CommRing T] [CommRing E] [Algebra T E] [Module.Free T E]
    [Module.Finite T E] [Field F] [IsAlgClosed F] (π : T →+* F) (g : E) (z : F) :
    ((LinearMap.charpoly (Algebra.lmul T E g)).map π).IsRoot z ↔
      ∃ χ : E →+* F, χ.comp (algebraMap T E) = π ∧ χ g = z := by
  refine ⟨Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.CharpolyRingHom.exists_ringHom_eq_of_isRoot_charpoly π g z, ?_⟩
  rintro ⟨χ, rfl, rfl⟩
  have hCH : Polynomial.aeval g (LinearMap.charpoly (Algebra.lmul T E g)) = 0 := by
    have h := LinearMap.aeval_self_charpoly (Algebra.lmul T E g : E →ₗ[T] E)
    rw [Polynomial.aeval_algHom_apply] at h
    simpa using congrArg (fun f : Module.End T E => f 1) h
  rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hCH, map_zero]

open Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixDifferential in
theorem forallCompleteAlgClosed_hasMonicEquationOverFiniteFree (κ : Type u) [Field κ] : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.ForallCompleteAlgClosed κ fun _ _ _ F _ I => HasMonicEquationOverFiniteFree κ I F := by
  classical
  intro A _ _ F _ _ _ _ I E _ _ _ _ _ _ g hg
  obtain ⟨a₀, p, z, -, hz⟩ := hg
  by_cases hA : Nontrivial A
  swap
  · rw [not_nontrivial_iff_subsingleton] at hA
    refine ⟨0, Fin.elim0, fun i => i.elim0, fun π _ _ => ?_⟩
    have : (1 : F) = 0 := by
      rw [← map_one π, Subsingleton.elim (1 : A) 0, map_zero]
    exact absurd this one_ne_zero
  let n := Module.finrank A E
  let b : Module.Basis (Fin n) A E := Module.finBasis A E
  obtain ⟨gs, hgs, hrep⟩ := exists_weilRestriction_solution (F := F) b p z
  let R' := MvPolynomial (Fin n) A
  let E' := R' ⊗[A] E
  let γ : E' := ∑ J, (X J : R') ⊗ₜ[A] b J
  let Pc : Polynomial R' := LinearMap.charpoly (Algebra.lmul R' E' γ)
  have hm : Pc.Monic := LinearMap.charpoly_monic _
  refine ⟨Pc.natDegree, fun i π => eval₂ π (gs π) (Pc.coeff i), fun i => hgs _, fun π hπ w => ?_⟩
  let π' : R' →+* F := eval₂Hom π (gs π)
  have hroot := isRoot_map_charpoly_lmul_iff R' E' π' γ w
  have hl : w ^ Pc.natDegree + ∑ i : Fin Pc.natDegree, eval₂ π (gs π) (Pc.coeff i) * w ^ (i : ℕ) =
      (Pc.map π').eval w := by
    conv_rhs => rw [hm.as_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => eval₂ π (gs π) (Pc.coeff i) * w ^ i)]
    simp [Polynomial.eval_finsetSum, Polynomial.map_sum, π']
    rfl
  have key : ∀ χ : E →+* F, χ.comp (algebraMap A E) = π → g χ = ∑ J, gs π J * χ (b J) := fun χ hχ => by
    have hA' := FiniteAlgebraCompletion.isAdmissible_map_of_finite I π hπ χ hχ
    obtain ⟨t, ht, -⟩ := existsUniqueSolution_forall κ E F _ p χ hA'
    rw [hz χ hA' t ht, hrep π hπ χ hχ t ht]
  have hπ'X : ∀ J, π' (X J) = gs π J := fun J => eval₂_X _ _ _
  have hπ'C : ∀ c, π' (C c) = π c := fun c => eval₂_C _ _ _
  rw [hl]
  refine Iff.trans hroot ?_
  constructor
  · rintro ⟨χ', h1, h2⟩
    have h1' : ∀ r, χ' (r ⊗ₜ[A] (1 : E)) = π' r := fun r => by
      rw [← h1]
      rfl
    let χ : E →+* F := χ'.comp (Algebra.TensorProduct.includeRight : E →ₐ[A] E').toRingHom
    have hχa : ∀ e, χ e = χ' ((1 : R') ⊗ₜ[A] e) := fun _ => rfl
    have hχ : χ.comp (algebraMap A E) = π := by
      ext c
      have e1 : (C c : R') = c • (1 : R') := by rw [smul_eq_C_mul, mul_one]
      have e2 : (1 : R') ⊗ₜ[A] algebraMap A E c = (C c : R') ⊗ₜ[A] (1 : E) := by
        rw [e1, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      show χ (algebraMap A E c) = π c
      rw [hχa, e2, h1', hπ'C]
    refine ⟨χ, hχ, ?_⟩
    rw [key χ hχ, ← h2, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    have e3 : (X J : R') ⊗ₜ[A] b J = ((X J : R') ⊗ₜ[A] (1 : E)) * ((1 : R') ⊗ₜ[A] b J) := by simp
    rw [e3, map_mul, h1', hπ'X, ← hχa]
  · rintro ⟨χ, hχ, rfl⟩
    let _ : Algebra A F := π.toAlgebra
    let fa : R' →ₐ[A] F := { π' with commutes' := fun c => by
                                      exact hπ'C c }
    let ga : E →ₐ[A] F := { χ with commutes' := fun c => DFunLike.congr_fun hχ c }
    have hfa : ∀ r, fa r = π' r := fun _ => rfl
    have hga : ∀ e, ga e = χ e := fun _ => rfl
    refine ⟨(Algebra.TensorProduct.productMap fa ga).toRingHom, ?_, ?_⟩
    · refine RingHom.ext fun r => ?_
      show Algebra.TensorProduct.productMap fa ga (r ⊗ₜ[A] (1 : E)) = π' r
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, hfa]
    · rw [key χ hχ]
      show Algebra.TensorProduct.productMap fa ga γ = _
      simp only [γ, map_sum, Algebra.TensorProduct.productMap_apply_tmul, hfa, hga, hπ'X]

end Desingularization.LogResolution.ThickLocalUniformization
