import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WeightGenerators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WeightGenerators
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra LaurentPolynomial
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {ι : Type*} [Fintype ι]

theorem mem_span_weightGenerators (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (ht : Transcendental i.fieldRange μ)
    {h : ι → K'} {η : ι → K} {d : ι → ℤ} (hh : ∀ t, h t = i (η t) * μ ^ d t)
    {M : ℕ} (hM : 0 < M) {u : K'} (hu0 : u ≠ 0) (l : ℤ) (F : K)
    (hf : i F * μ ^ l ∈ Algebra.adjoin vk.integer (Set.range h)) (B : Subalgebra vk.integer K')
    (hB : ∀ t, normalizedPower h d u M t ∈ B) : i F * μ ^ l ∈ Submodule.span B (weightGenerators h d u M l) := by
  classical
  rw [Algebra.adjoin_range_eq_range_aeval] at hf
  obtain ⟨p, hp⟩ := hf
  let w : (ι →₀ ℕ) → ℤ := fun α => ∑ t, (α t : ℤ) * d t
  let g : (ι →₀ ℕ) → K := fun α => algebraMap k K ((p.coeff α : vk.integer) : k) * ∏ t, η t ^ α t
  have hterm : ∀ α : ι →₀ ℕ, algebraMap k K' ((p.coeff α : vk.integer) : k) * ∏ t, h t ^ α t = i (g α) * μ ^ (w α) := by
    intro α
    rw [prod_pow_eq_algHom_mul_pow i hμ hh, map_mul, AlgHom.commutes]
    ring
  have hsum : evalLaurent i μ hμ (∑ α ∈ p.support, AddMonoidAlgebra.single (w α) (g α)) =
      evalLaurent i μ hμ (AddMonoidAlgebra.single l F) := by
    rw [map_sum, evalLaurent_single]
    simp_rw [evalLaurent_single]
    rw [← hp]
    change _ = MvPolynomial.eval₂ (algebraMap vk.integer K') h p
    rw [MvPolynomial.eval₂_eq']
    exact Finset.sum_congr rfl fun α _ => (hterm α).symm
  have heq := evalLaurent_injective i μ hμ ht hsum
  have hF : F = ∑ α ∈ p.support, if w α = l then g α else 0 := by
    have := congrArg (fun x : K[T;T⁻¹] => x.coeff l) heq
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply] at this
    rw [this, if_pos trivial]
  have hval : i F * μ ^ l = ∑ α ∈ p.support,
      if w α = l then algebraMap k K' ((p.coeff α : vk.integer) : k) * ∏ t, h t ^ α t else 0 := by
    rw [hF, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs with hα
    · rw [hterm, hα]
    · simp
  rw [hval]
  refine Submodule.sum_mem _ fun α _ => ?_
  split_ifs with hα
  · obtain ⟨hdvd, hfac⟩ := prod_pow_eq_prod_normalizedPower_mul (h := h) hu0 hM α l hα
    rw [hfac]
    have hP : algebraMap k K' ((p.coeff α : vk.integer) : k) * ∏ t, normalizedPower h d u M t ^ (α t / M) ∈ B :=
      B.mul_mem (B.algebraMap_mem (p.coeff α)) (Subalgebra.prod_mem _ fun t _ => B.pow_mem (hB t) _)
    have e : algebraMap k K' ((p.coeff α : vk.integer) : k) * ((∏ t, normalizedPower h d u M t ^ (α t / M)) *
        (u ^ ((l - ∑ t, ((α t % M : ℕ) : ℤ) * d t) / M) * ∏ t, h t ^ (α t % M))) =
        (⟨_, hP⟩ : B) • (u ^ ((l - ∑ t, ((α t % M : ℕ) : ℤ) * d t) / M) * ∏ t, h t ^ (α t % M)) := by
      rw [Subalgebra.smul_def]; simp only; ring
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨fun t => α t % M, fun t => Nat.mod_lt _ hM, hdvd, rfl⟩)
  · exact Submodule.zero_mem _

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WeightGenerators
