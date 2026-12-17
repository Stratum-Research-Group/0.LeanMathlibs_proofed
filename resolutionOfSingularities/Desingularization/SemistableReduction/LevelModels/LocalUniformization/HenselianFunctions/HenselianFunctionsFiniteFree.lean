import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.WeilRestrictionGenericPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CharpolyRootBounds
open MvPolynomial
open scoped TensorProduct
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace IsHenselianFunction

variable {A : Type u} [CommRing A] {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
  [IsAlgClosed F]

theorem henselianFunctionFiniteFree (I : Ideal A) : HenselianFunctionFiniteFree A F I := by
  classical
  intro E _ _ _ _ g hg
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
  obtain ⟨gs, hgs, hrep⟩ := exists_isHenselianFunction_basis_coords (F := F) b I p z
  choose a ha using hgs
  let R' := MvPolynomial (Fin n) A
  let E' := R' ⊗[A] E
  let γ : E' := ∑ J, (X J : R') ⊗ₜ[A] b J
  let Pc : Polynomial R' := LinearMap.charpoly (Algebra.lmul R' E' γ)
  have hm : Pc.Monic := LinearMap.charpoly_monic _
  refine ⟨Pc.natDegree, fun i π => eval₂ π (fun J => gs J π) (Pc.coeff i), fun i => ?_, fun π hπ w => ?_⟩
  · obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective
      (eval₂ (Ideal.Quotient.mk I) (fun l => Ideal.Quotient.mk I (a l)) (Pc.coeff i))
    exact ⟨c, isHenselianFunctionWithResidue_eval₂ (fun π => π) (Ideal.Quotient.mk I) (fun c a h => isHenselianFunctionWithResidue_eval_of_mk_eq I c a h)
      (fun π J => gs J π) a ha _ c hc⟩
  let π' : R' →+* F := eval₂Hom π (fun J => gs J π)
  have hroot := charpolyRootsEqValues R' E' F π' γ w
  have hl : w ^ Pc.natDegree + ∑ i : Fin Pc.natDegree, eval₂ π (fun J => gs J π) (Pc.coeff i) * w ^ (i : ℕ) =
      (Pc.map π').eval w := by
    conv_rhs => rw [hm.as_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => eval₂ π (fun J => gs J π) (Pc.coeff i) * w ^ i)]
    simp [Polynomial.eval_finsetSum, Polynomial.map_sum, π']
    rfl
  have key : ∀ χ : E →+* F, χ.comp (algebraMap A E) = π → g χ = ∑ J, gs J π * χ (b J) := fun χ hχ => by
    have hA' := isAdmissiblePoint_map_of_comp_algebraMap I π hπ χ hχ
    obtain ⟨t, ht, -⟩ := existsUnique_isHenselSolution p χ hA'
    rw [hz χ hA' t ht, hrep π hπ χ hχ t ht]
  have hπ'X : ∀ J, π' (X J) = gs J π := fun J => eval₂_X _ _ _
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

end IsHenselianFunction

theorem henselianFunctionFiniteFree_forall_completeAlgClosed : IsTrueForCompleteAlgClosed.{u} HenselianFunctionFiniteFree := fun _ _ _ _ _ _ _ I => IsHenselianFunction.henselianFunctionFiniteFree I

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
