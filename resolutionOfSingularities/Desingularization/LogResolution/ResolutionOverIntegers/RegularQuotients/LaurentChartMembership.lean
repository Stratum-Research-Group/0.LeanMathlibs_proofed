import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.LaurentEvaluation
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.LaurentEvaluationPrimes
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc AddMonoidAlgebra
universe u

section
variable {Λ K₁ K₂ : Type u} [CommRing Λ] [Field K₁] [Field K₂] [Algebra Λ K₁] [Algebra K₁ K₂] [Algebra Λ K₂]
  [IsScalarTower Λ K₁ K₂] {r : ℕ}

theorem zpow_mem_of_inv_mem (S : Subalgebra Λ K₂) {w : K₂} (h1 : w ∈ S) (h2 : w⁻¹ ∈ S) (n : ℤ) : w ^ n ∈ S := by
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem h1 m
  | negSucc m => rw [zpow_negSucc, ← inv_pow]; exact pow_mem h2 _

theorem coord_mem_laurentChart (B : Subalgebra Λ K₁) (z : Fin r → K₂) (j : Fin r) : z j ∈ laurentChart B z :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))

theorem inv_coord_mem_laurentChart (B : Subalgebra Λ K₁) (z : Fin r → K₂) (j : Fin r) : (z j)⁻¹ ∈ laurentChart B z :=
  Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)

theorem algebraMap_mem_laurentChart (B : Subalgebra Λ K₁) (z : Fin r → K₂) {b : K₁} (hb : b ∈ B) :
    algebraMap K₁ K₂ b ∈ laurentChart B z :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨b, hb, rfl⟩))

theorem laurentMonomial_mem_laurentChart (B : Subalgebra Λ K₁) (z : Fin r → K₂) (k : Fin r → ℤ) : laurentMonomial z k ∈ laurentChart B z :=
  Subalgebra.prod_mem _ fun j _ => zpow_mem_of_inv_mem _ (coord_mem_laurentChart B z j) (inv_coord_mem_laurentChart B z j) _

theorem laurentEval_mem_laurentChart (B : Subalgebra Λ K₁) (z : Fin r → K₂) (hz : ∀ j, z j ≠ 0)
    (G : AddMonoidAlgebra K₁ (Fin r → ℤ)) (hG : ∀ k, G.coeff k ∈ B) :
    laurentEval (algebraMap K₁ K₂) z hz G ∈ laurentChart B z := by
  rw [laurentEval_eq_sum]
  exact Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ (algebraMap_mem_laurentChart B z (hG k)) (laurentMonomial_mem_laurentChart B z k)

theorem exists_laurentEval_eq_of_mem_laurentChart (B : Subalgebra Λ K₁) (z : Fin r → K₂) (hz : ∀ j, z j ≠ 0) {y : K₂}
    (hy : y ∈ laurentChart B z) :
    ∃ g : AddMonoidAlgebra B (Fin r → ℤ), laurentEval ((algebraMap K₁ K₂).comp (algebraMap B K₁)) z hz g = y := by
  let Ψ := laurentEval ((algebraMap K₁ K₂).comp (algebraMap B K₁)) z hz
  have hle : (laurentChart B z).toSubring ≤ Ψ.range := by
    rw [laurentChart, Algebra.adjoin_eq_ring_closure, Subring.closure_le]
    rintro w (⟨c, rfl⟩ | (hw | ⟨j, rfl⟩) | ⟨j, hj⟩)
    · refine ⟨single 0 (algebraMap Λ B c), ?_⟩
      simp only [Ψ, laurentEval_single, laurentMonomial_zero, mul_one, RingHom.coe_comp, Function.comp_apply]
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    · obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.1 hw
      refine ⟨single 0 ⟨b, hb⟩, ?_⟩
      simp only [Ψ, laurentEval_single, laurentMonomial_zero, mul_one, RingHom.coe_comp, Function.comp_apply]
      rfl
    · refine ⟨single (stdBasisVector j) 1, ?_⟩
      simp only [Ψ, laurentEval_single, laurentMonomial_stdBasisVector, map_one, one_mul]
    · refine ⟨single (-stdBasisVector j) 1, ?_⟩
      simp only [Ψ, laurentEval_single, laurentMonomial_neg, laurentMonomial_stdBasisVector, map_one, one_mul]
      exact hj.symm
  obtain ⟨g, hg⟩ := hle hy
  exact ⟨g, hg⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.LaurentEvaluationPrimes
