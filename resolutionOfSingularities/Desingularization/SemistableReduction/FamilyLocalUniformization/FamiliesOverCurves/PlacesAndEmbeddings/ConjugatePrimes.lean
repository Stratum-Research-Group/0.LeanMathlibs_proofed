import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.PlacesAndEmbeddings.PlacesAtRamifiedLevelsDefs
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.PurelyInseparable.Basic
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
namespace PrimesConjugateInNormalExtension
open Polynomial

theorem exists_pow_mem_range_of_forall_algEquiv_apply_eq {F N : Type*} [Field F] [Field N] [Algebra F N] [hN : Normal F N] (y : N)
    (hy : ∀ σ : N ≃ₐ[F] N, σ y = y) : ∃ n : ℕ, y ^ ringExpChar F ^ n ∈ (algebraMap F N).range := by
  classical
  rw [← minpoly.natSepDegree_eq_one_iff_pow_mem (ringExpChar F)]
  have hint : IsIntegral F y := hN.isIntegral y
  rw [natSepDegree_eq_of_splits (E := N) _ (hN.splits y), Finset.card_eq_one]
  refine ⟨y, ?_⟩
  ext x
  rw [Multiset.mem_toFinset, Finset.mem_singleton, ← isConjRoot_iff_mem_minpoly_aroots hint,
    isConjRoot_iff_exists_algEquiv]
  constructor
  · rintro ⟨σ, h⟩
    rw [← σ.symm_apply_apply x, h, hy]
  · rintro rfl
    exact ⟨AlgEquiv.refl, rfl⟩

theorem smulCommClass_algEquiv (O F N : Type*) [CommRing O] [Field F] [Algebra O F] [Field N] [Algebra F N] [Algebra O N]
    [IsScalarTower O F N] : SMulCommClass (N ≃ₐ[F] N) O N :=
  ⟨fun g r x => by
    simp only [Algebra.smul_def, AlgEquiv.smul_def, map_mul, IsScalarTower.algebraMap_apply O F N, AlgEquiv.commutes]⟩

end PrimesConjugateInNormalExtension

open Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.PrimesConjugateInNormalExtension in
open scoped Pointwise in
theorem primes_conjugate_in_normal_extension : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.PrimesConjugateInNormalExtension.{u} := by
  intro O _ _ _ F _ _ _ N _ _ _ _ _ _ P Q hP hQ hPQ
  classical
  have : SMulCommClass (N ≃ₐ[F] N) O N := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.PrimesConjugateInNormalExtension.smulCommClass_algEquiv O F N
  cases nonempty_fintype (N ≃ₐ[F] N)
  have key : ∀ (P Q : Ideal (integralClosure O N)), P.IsPrime → Q.IsPrime →
      P.comap (algebraMap O (integralClosure O N)) = Q.comap (algebraMap O (integralClosure O N)) →
      ∀ b ∈ Q, ∃ g : N ≃ₐ[F] N, g • b ∈ P := by
    intro P Q hP hQ hPQ b hb
    set c : integralClosure O N := ∏ g : N ≃ₐ[F] N, g • b with hc
    have hfix : ∀ σ : N ≃ₐ[F] N, σ (c : N) = (c : N) := fun σ =>
      congrArg Subtype.val (Finset.smul_prod_perm b σ)
    obtain ⟨n, f, hf⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.PrimesConjugateInNormalExtension.exists_pow_mem_range_of_forall_algEquiv_apply_eq (c : N) hfix
    have hfi : IsIntegral O f := by
      rw [← isIntegral_algebraMap_iff (B := N), hf]
      exact c.2.pow _
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hfi
    have hac : algebraMap O (integralClosure O N) a = c ^ ringExpChar F ^ n := by
      apply Subtype.ext
      change algebraMap O N a = (c : N) ^ ringExpChar F ^ n
      rw [IsScalarTower.algebraMap_apply O F N, ha, hf]
    have hcQ : c ∈ Q := hQ.prod_mem_iff.mpr ⟨1, Finset.mem_univ 1, (one_smul (N ≃ₐ[F] N) b).symm ▸ hb⟩
    have haP : a ∈ P.comap (algebraMap O (integralClosure O N)) := by
      rw [hPQ, Ideal.mem_comap, hac]
      exact Ideal.pow_mem_of_mem _ hcQ _ (pow_pos (expChar_pos F _) n)
    rw [Ideal.mem_comap, hac] at haP
    obtain ⟨g, -, hg⟩ := hP.prod_mem_iff.mp (hP.mem_of_pow_mem _ haP)
    exact ⟨g, hg⟩
  have this : ∀ (P Q : Ideal (integralClosure O N)), P.IsPrime → Q.IsPrime →
      P.comap (algebraMap O (integralClosure O N)) = Q.comap (algebraMap O (integralClosure O N)) →
      ∃ g ∈ (⊤ : Finset (N ≃ₐ[F] N)), Q ≤ g • P := by
    intro P Q hP hQ hPQ
    rw [← Ideal.subset_union_prime 1 1 (fun _ _ _ _ ↦ hP.smul _)]
    intro b hb
    obtain ⟨g, hg⟩ := key P Q hP hQ hPQ b hb
    exact Set.mem_biUnion (Finset.mem_univ g⁻¹) (Ideal.mem_inv_pointwise_smul_iff.mpr hg)
  obtain ⟨g, -, hg⟩ := this P Q hP hQ hPQ
  obtain ⟨g', -, hg'⟩ := this Q (g • P) hQ (hP.smul g) ((P.under_smul O g).trans hPQ).symm
  have hQP : Q = g • P := le_antisymm hg (smul_eq_of_le_smul (hg.trans hg') ▸ hg')
  refine ⟨g⁻¹, fun b b' hbb' => ?_⟩
  have hb' : b' = g⁻¹ • b := Subtype.ext hbb'
  rw [hQP, hb', Ideal.mem_pointwise_smul_iff_inv_smul_mem]

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
