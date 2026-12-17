import Foliation.AllRanks.Global.Stages.QuotientChartAtClosedPointStatement

noncomputable section

set_option linter.style.haveILetI false
set_option maxHeartbeats 4000000

universe u

namespace Foliation.AllRanks.Global.Stages.QuotientChart

open Desingularization.LogRegularModels Compat.Torification Stages FieldCriterion Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def pointwiseStabilizer (K : IntermediateField k E) (B : Subalgebra k E) : Subgroup (E ≃ₐ[K] E) where
  carrier := {σ | ∀ b ∈ B, σ b = b}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro σ τ hσ hτ b hb
    show σ (τ b) = b
    rw [hτ b hb, hσ b hb]
  inv_mem' := by
    intro σ hσ b hb
    show σ.symm b = b
    conv_lhs => rw [← hσ b hb]
    exact σ.symm_apply_apply b

theorem fg_awayE {C : Subalgebra k E} (hC : C.FG) (g : E) : (awayE C g).FG := by
  obtain ⟨s, hs⟩ := hC
  refine ⟨insert g⁻¹ s, le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le ?_
    intro y hy
    rw [Finset.coe_insert] at hy
    rcases hy with rfl | hy
    · exact inv_mem_awayE_self C g
    · exact subalgebra_le_awayE C g (hs ▸ Algebra.subset_adjoin hy)
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · rw [← hs]
      exact Algebra.adjoin_mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)
    · rintro _ rfl
      exact Algebra.subset_adjoin (by rw [Finset.coe_insert]; exact Set.mem_insert _ _)

theorem aut_fixes_awayE {K : IntermediateField k E} {σ : E ≃ₐ[K] E} {N : Subalgebra k E} {h : E}
    (hN : ∀ y ∈ N, σ y = y) (hh : σ h = h) : ∀ y ∈ awayE N h, σ y = y := by
  have hle : awayE N h ≤ AlgHom.equalizer ((σ : E →ₐ[K] E).restrictScalars k) (AlgHom.id k E) := by
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · intro c hc
      rw [SetLike.mem_coe, AlgHom.mem_equalizer]
      exact hN c hc
    · rintro _ rfl
      rw [SetLike.mem_coe, AlgHom.mem_equalizer]
      show σ h⁻¹ = h⁻¹
      rw [map_inv₀, hh]
  exact fun y hy => (AlgHom.mem_equalizer _ _ _).1 (hle hy)

theorem exists_div_of_mem_toE_locAt (K : IntermediateField k E) {A0 : Subalgebra k K} {p : Ideal A0} (hp : p.IsPrime) {y : E}
    (hy : y ∈ Statement.mapToExtension K (localizationAt A0 p)) :
    ∃ a s : E, a ∈ Statement.mapToExtension K A0 ∧ s ∈ Statement.mapToExtension K A0 ∧ s ≠ 0 ∧
      s⁻¹ ∈ Statement.mapToExtension K (localizationAt A0 p) ∧ y = a / s := by
  obtain ⟨y', hy', rfl⟩ := hy
  obtain ⟨a, s, hs, e⟩ := (InvariantIdeals.mem_localizationAt_iff_div hp).1 hy'
  have hs0 : ((s : K) : E) ≠ 0 := by
    intro h0; apply InvariantIdeals.coe_ne_zero_of_not_mem hs; exact_mod_cast h0
  refine ⟨((a : K) : E), ((s : K) : E), ⟨a, a.2, rfl⟩, ⟨s, s.2, rfl⟩, hs0, ⟨(s : K)⁻¹, InvariantIdeals.inv_mem_localizationAt_of_not_mem s hs,
    map_inv₀ K.val _⟩, ?_⟩
  show K.val y' = _
  rw [e, map_div₀]; rfl

end Foliation.AllRanks.Global.Stages.QuotientChart
