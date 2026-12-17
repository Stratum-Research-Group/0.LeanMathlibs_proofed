import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LaurentConstantTerm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WeightGenerators
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization LaurentPolynomial
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem comap_normalization_adjoin_eq (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (ht : Transcendental i.fieldRange μ)
    {M : ℕ} (hM : 0 < M) {c : K} (hc : c ≠ 0) (C : Subalgebra vk.integer K) :
    (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (i '' (C : Set K) ∪ {μ ^ M * i c, (μ ^ M * i c)⁻¹}))).comap (i.restrictScalars vk.integer) =
      GlobalPrincipalization.normalization C := by
  set D := Algebra.adjoin vk.integer (i '' (C : Set K) ∪ {μ ^ M * i c, (μ ^ M * i c)⁻¹})
  ext x
  rw [Subalgebra.mem_comap, mem_normalization_iff, mem_normalization_iff]
  constructor
  · rintro ⟨p, hpm, hp⟩
    choose φ hφ hφC using fun j => exists_evalLaurent_eq_coeff_zero_mem i μ hμ hM hc C (p.coeff j).2
    set n := p.natDegree
    have hΨ : (∑ j ∈ Finset.range (n + 1), φ j * AddMonoidAlgebra.single 0 (x ^ j)) = 0 := by
      apply evalLaurent_injective i μ hμ ht
      rw [map_zero, map_sum]
      simp_rw [map_mul, evalLaurent_single, zpow_zero, mul_one, hφ, map_pow]
      rw [Polynomial.eval₂_eq_sum_range] at hp
      exact hp
    have h0 : ∑ j ∈ Finset.range (n + 1), (φ j).coeff 0 * x ^ j = 0 := by
      have := congrArg (fun y : K[T;T⁻¹] => y.coeff 0) hΨ
      simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
        AddMonoidAlgebra.coeff_mul_single_zero] at this
      exact this
    have hn : (φ n).coeff 0 = 1 := by
      have h1 : φ n = 1 := by
        apply evalLaurent_injective i μ hμ ht
        rw [hφ, map_one, hpm.coeff_natDegree]; rfl
      rw [h1, AddMonoidAlgebra.one_def]
      exact Finsupp.single_eq_same
    let Q : Polynomial C := ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j ⟨(φ j).coeff 0, hφC j⟩
    refine ⟨Q, ?_, ?_⟩
    · apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one n
      · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
        exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
      · rw [Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_monomial_apply]
        rw [Finset.sum_ite_eq' (Finset.range (n + 1)) n, if_pos (Finset.self_mem_range_succ n)]
        exact Subtype.ext hn
    · rw [Polynomial.eval₂_finsetSum]
      simp only [Polynomial.eval₂_monomial]
      exact h0
  · intro hx
    let ψ : C →ₐ[vk.integer] D := (((i.restrictScalars vk.integer).comp C.val).restrictScalars vk.integer).codRestrict D
      (fun a => Algebra.subset_adjoin (Or.inl ⟨a, a.2, rfl⟩))
    exact hx.map_of_comp_eq ψ.toRingHom i.toRingHom (by ext; rfl)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WeightGenerators
