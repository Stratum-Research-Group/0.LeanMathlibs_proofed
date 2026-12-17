import Desingularization.SemistableReduction.ImmediateRadicialExtensions.IntermediateFieldConnectedness
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PurelyInseparableConnectedness
open Polynomial IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumSimpleExtension

variable {p : ℕ} [Fact p.Prime]

theorem exists_separable_aeval_pow_char_pow_eq_zero {C N : Type u} [Field C] [Field N] [Algebra C N] [CharP C p] (a : N) {x : N}
    (hx : IsAlgebraic (adjoin C {a}) x) :
    ∃ (n : ℕ) (g : (adjoin C {a})[X]), g.Separable ∧ aeval (x ^ p ^ n) g = 0 := by
  haveI : CharP N p := charP_of_injective_algebraMap (algebraMap C N).injective p
  haveI : CharP (adjoin C {a}) p :=
    (algebraMap (adjoin C {a}) N).charP (algebraMap (adjoin C {a}) N).injective p
  obtain ⟨n, g, hg, he⟩ := exists_separable_of_irreducible (p := p)
    (minpoly.irreducible hx.isIntegral) (Fact.out : p.Prime).ne_zero
  refine ⟨n, g, hg, ?_⟩
  rw [← expand_aeval, he, minpoly.aeval]

theorem exists_separable_eval_algHom_pow_char_pow_eq_zero {C N S : Type u} [Field C] [Field N] [Field S] [Algebra C N] [Algebra C S]
    [CharP C p] (φ : N →ₐ[C] S) (a : N) {x : N} (hx : IsAlgebraic (adjoin C {a}) x) :
    ∃ n : ℕ, ∃ P : S[X], P.Separable ∧ P.eval (φ (x ^ p ^ n)) = 0 ∧
      ∀ i, P.coeff i ∈ adjoin C {φ a} := by
  obtain ⟨n, g, hg, hgx⟩ := exists_separable_aeval_pow_char_pow_eq_zero (p := p) a hx
  let ψ : adjoin C {a} →+* S := φ.toRingHom.comp (algebraMap (adjoin C {a}) N)
  refine ⟨n, g.map ψ, hg.map, ?_, fun i => ?_⟩
  · rw [eval_map, show φ (x ^ p ^ n) = φ.toRingHom (x ^ p ^ n) from rfl, ← hom_eval₂, ← aeval_def,
      hgx, map_zero]
  · rw [coeff_map]
    have hm : (adjoin C {a}).map φ = adjoin C {φ a} := by
      rw [adjoin_map, Set.image_singleton]
    rw [← hm]
    exact ⟨_, (g.coeff i).2, rfl⟩

theorem exists_pos_le_norm_sub_algebraMap_of_not_mem_range {C N : Type u} [NormedField C] [NormedField N] [NormedAlgebra C N]
    [CompleteSpace C] {a : N} (ha : a ∉ Set.range (algebraMap C N)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : C, δ ≤ ‖a - algebraMap C N c‖ := by
  have hiso : Isometry (algebraMap C N) :=
    AddMonoidHomClass.isometry_of_norm (algebraMap C N) fun c => norm_algebraMap' N c
  have hcl : IsClosed (Set.range (algebraMap C N)) :=
    (hiso.isUniformInducing.isComplete_range).isClosed
  have : a ∉ closure (Set.range (algebraMap C N)) := by rwa [hcl.closure_eq]
  rw [Metric.mem_closure_iff] at this
  push_neg at this
  obtain ⟨δ, hδ, h⟩ := this
  exact ⟨δ, hδ, fun c => by rw [← dist_eq_norm]; exact h _ ⟨c, rfl⟩⟩

end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumSimpleExtension
