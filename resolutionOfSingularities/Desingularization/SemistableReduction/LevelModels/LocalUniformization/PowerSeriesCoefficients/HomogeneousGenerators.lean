import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SpanWeightGenerators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WeightGenerators
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra LaurentPolynomial
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_homogeneous_generators (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) {E : Subalgebra vk.integer K'} (hinv : IsWeightInvariant i μ E)
    (hfg : E.FG) : ∃ H : Finset K', (∀ x ∈ H, x ∈ E ∧ ∃ η : K, ∃ m : ℤ, x = i η * μ ^ m) ∧
      Algebra.adjoin vk.integer (H : Set K') = E := by
  classical
  obtain ⟨T, hT⟩ := hfg
  have hTE : ∀ t ∈ T, t ∈ E := fun t ht => hT ▸ Algebra.subset_adjoin ht
  choose φ hφ hφE using fun t : T => exists_homogeneous_decomposition_mem i μ hμ hinv (hTE t.1 t.2)
  let H : Finset K' := Finset.univ.biUnion fun t : T =>
    (φ t).coeff.support.image fun m => evalLaurent i μ hμ (AddMonoidAlgebra.single m ((φ t).coeff m))
  refine ⟨H, fun x hx => ?_, le_antisymm (Algebra.adjoin_le fun x hx => ?_) ?_⟩
  · obtain ⟨t, -, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨hφE t m, _, m, evalLaurent_single _ _ _ _ _⟩
  · obtain ⟨t, -, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hx
    exact hφE t m
  · rw [← hT]
    refine Algebra.adjoin_le fun t ht => ?_
    have e := hφ ⟨t, ht⟩
    simp only at e
    rw [SetLike.mem_coe, ← e, evalLaurent_eq_sum_single]
    refine Subalgebra.sum_mem _ fun m hm => Algebra.subset_adjoin ?_
    exact Finset.mem_biUnion.2 ⟨⟨t, ht⟩, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩

variable {ι : Type*} [Fintype ι]

theorem exists_eq_mul_pow_of_mem_weightGenerators (i : K →ₐ[k] K') {μ : K'} (hμ : μ ≠ 0) {h : ι → K'} {η : ι → K} {d : ι → ℤ}
    (hh : ∀ t, h t = i (η t) * μ ^ d t) (M : ℕ) (c : K) (l : ℤ) {z : K'}
    (hz : z ∈ weightGenerators h d (μ ^ M * i c) M l) : ∃ g, z = i g * μ ^ l := by
  obtain ⟨r, -, hdvd, rfl⟩ := hz
  have he := Int.mul_ediv_cancel' hdvd
  set e := (l - ∑ t, (r t : ℤ) * d t) / M
  refine ⟨c ^ e * ∏ t, η t ^ r t, ?_⟩
  rw [prod_pow_eq_algHom_mul_pow i hμ hh r, mul_zpow, ← zpow_natCast μ M, ← zpow_mul, map_mul, map_zpow₀]
  have hl : l = (M : ℤ) * e + ∑ t, (r t : ℤ) * d t := by omega
  rw [hl, zpow_add₀ hμ]
  ring

theorem weightGenerators_subset {h : ι → K'} {d : ι → ℤ} {E : Subalgebra vk.integer K'} (hE : ∀ t, h t ∈ E) {u : K'}
    (hu : IsUnitIn E u) (M : ℕ) (l : ℤ) : weightGenerators h d u M l ⊆ E := by
  rintro z ⟨r, -, -, rfl⟩
  exact E.mul_mem (zpow_mem_of_isUnitIn hu _) (Subalgebra.prod_mem _ fun t _ => E.pow_mem (hE t) _)

theorem mem_of_mem_span_of_subset {B : Subalgebra vk.integer K'} {S : Set K'} (hS : S ⊆ B) {x : K'}
    (hx : x ∈ Submodule.span B S) : x ∈ B := by
  induction hx using Submodule.span_induction with
  | mem x h => exact hS h
  | zero => exact B.zero_mem
  | add x y _ _ a b => exact B.add_mem a b
  | smul b x _ a => rw [Subalgebra.smul_def]; exact B.mul_mem b.2 a

theorem mem_span_of_le {B R : Subalgebra vk.integer K'} (hle : B ≤ R) {S : Set K'} {x : K'}
    (hx : x ∈ Submodule.span B S) : x ∈ Submodule.span R S := by
  induction hx using Submodule.span_induction with
  | mem x h => exact Submodule.subset_span h
  | zero => exact Submodule.zero_mem _
  | add x y _ _ a b => exact Submodule.add_mem _ a b
  | smul b x _ a =>
    have : b • x = (⟨b, hle b.2⟩ : R) • x := by simp [Subalgebra.smul_def]
    rw [this]; exact Submodule.smul_mem _ _ a

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WeightGenerators
