import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.WeightedElements
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

section
variable {π : IdealSheaf vk K'} {R' : Subalgebra vk.integer K'}

theorem one_mem_monomials (hπ : π R' ⊆ R') : (1 : K') ∈ monomials π R' := by
  refine ⟨R'.one_mem, one_ne_zero, fun f hf => ⟨hπ hf, 1, ?_⟩⟩
  show f ^ 1 ∈ Submodule.span R' {(1 : K')}
  rw [Submodule.mem_span_singleton]
  exact ⟨⟨f, hπ hf⟩, by simp [Subalgebra.smul_def]⟩

theorem mul_mem_monomials {a b : K'} (ha : a ∈ monomials π R') (hb : b ∈ monomials π R') : a * b ∈ monomials π R' := by
  refine ⟨R'.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, fun f hf => ⟨(ha.2.2 hf).1, ?_⟩⟩
  obtain ⟨p, hp⟩ := (ha.2.2 hf).2
  obtain ⟨q, hq⟩ := (hb.2.2 hf).2
  refine ⟨p + q, ?_⟩
  change f ^ p ∈ Submodule.span R' {a} at hp
  change f ^ q ∈ Submodule.span R' {b} at hq
  show f ^ (p + q) ∈ Submodule.span R' {a * b}
  rw [Submodule.mem_span_singleton] at hp hq ⊢
  obtain ⟨r, hr⟩ := hp
  obtain ⟨s, hs⟩ := hq
  refine ⟨r * s, ?_⟩
  rw [pow_add, ← hr, ← hs]
  simp only [Subalgebra.smul_def, Subalgebra.coe_mul]
  ring

theorem mul_inv_mem_monomials {a b : K'} (ha : a ∈ monomials π R') (hb : IsUnitIn R' b) : a * b⁻¹ ∈ monomials π R' := by
  refine ⟨R'.mul_mem ha.1 hb.2.2, mul_ne_zero ha.2.1 (inv_ne_zero hb.2.1), fun f hf => ⟨(ha.2.2 hf).1, ?_⟩⟩
  obtain ⟨p, hp⟩ := (ha.2.2 hf).2
  refine ⟨p, ?_⟩
  change f ^ p ∈ Submodule.span R' {a} at hp
  show f ^ p ∈ Submodule.span R' {a * b⁻¹}
  rw [Submodule.mem_span_singleton] at hp ⊢
  obtain ⟨r, hr⟩ := hp
  refine ⟨r * ⟨b, hb.1⟩, ?_⟩
  rw [← hr]
  simp only [Subalgebra.smul_def, Subalgebra.coe_mul]
  have := hb.2.1
  simp only [smul_eq_mul]
  field_simp

theorem mem_monomials_of_mem_closure {M : Set K'} (hπ : π R' ⊆ R') (hM : M ⊆ monomials π R') :
    ∀ m ∈ Submonoid.closure M, m ∈ monomials π R' := by
  intro m hm
  induction hm using Submonoid.closure_induction with
  | mem x hx => exact hM hx
  | one => exact one_mem_monomials hπ
  | mul x y _ _ hx hy => exact mul_mem_monomials hx hy
end

theorem hasWeight_mul_inv {i : K →ₐ[k] K'} {μ : K'} (hμ : μ ≠ 0) {n l : ℤ} {t m : K'} (ht : HasWeight i μ (n + l) t)
    (hm : HasWeight i μ n m) (hm0 : m ≠ 0) : HasWeight i μ l (t * m⁻¹) := by
  obtain ⟨g, rfl⟩ := ht
  obtain ⟨g', rfl⟩ := hm
  have hg' : i g' ≠ 0 := left_ne_zero_of_mul hm0
  refine ⟨g * g'⁻¹, ?_⟩
  rw [map_mul, map_inv₀, zpow_add₀ hμ]
  have : μ ^ n ≠ 0 := zpow_ne_zero n hμ
  field_simp

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial
