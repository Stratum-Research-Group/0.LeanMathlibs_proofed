import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.UnramifiedRigidityModT
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.UnramifiedRigidity

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

theorem mixedOpenOfGeneratedModT (k : Type u) [Field k] : MixedOpenOfGeneratedModT k := by
  intro K _ _ A r C T p hp P' E' _ _ _ _ _ σ hT hP hres
  let U : Set K := {x | ∃ a : A, (a : K) = x ∧ Ideal.Quotient.mk (Ideal.span {T}) a ∈ Set.range σ}
  have hk : ∀ c : k, algebraMap k K c ∈ U := fun c => ⟨algebraMap k A c, rfl, algebraMap k E' c, σ.commutes c⟩
  have lift : ∀ y ∈ Algebra.adjoin k (Set.range σ ∪
      {y | ∃ b, ∃ a : A, (a : K) = C.ω b ∧ y = Ideal.Quotient.mk (Ideal.span {T}) a}),
      ∃ a : A, Ideal.Quotient.mk _ a = y ∧ (a : K) ∈ Subring.closure (U ∪ Set.range C.ω) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | ⟨b, a, ha, rfl⟩
      · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨a, rfl, Subring.subset_closure (Or.inl ⟨a, rfl, hy⟩)⟩
      · exact ⟨a, rfl, Subring.subset_closure (Or.inr ⟨b, ha.symm⟩)⟩
    | algebraMap c => exact ⟨algebraMap k A c, rfl, Subring.subset_closure (Or.inl (hk c))⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl, ha⟩ := hx
      obtain ⟨b, rfl, hb⟩ := hy
      exact ⟨a + b, map_add _ _ _, Subring.add_mem _ ha hb⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl, ha⟩ := hx
      obtain ⟨b, rfl, hb⟩ := hy
      exact ⟨a * b, map_mul _ _ _, Subring.mul_mem _ ha hb⟩
  refine ⟨U, by rintro _ ⟨a, rfl, -⟩; exact a.2, hk, ?_, fun f hf => ?_⟩
  · rintro _ ⟨a, rfl, e, he⟩
    exact unramifiedRigidityModT k K A T p hp P' E' σ.toRingHom hT hP a ⟨e, he⟩
  · obtain ⟨v, w, hw, hfw, hv, hw'⟩ := hres (Ideal.Quotient.mk _ ⟨f, hf⟩)
    obtain ⟨a, rfl, ha⟩ := lift v hv
    obtain ⟨b, rfl, hb⟩ := lift w hw'
    obtain ⟨w', hw'⟩ := hw.exists_right_inv
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective w'
    refine ⟨a, ha, b, hb, ⟨b', b'.2, ?_⟩, ?_⟩
    · exact (ExpansionRestriction.mem_spanIn_singleton_iff_mk_eq_zero A T (b * b' - 1)).2 (by rw [map_sub, map_mul, hw', map_one, sub_self])
    · exact (ExpansionRestriction.mem_spanIn_singleton_iff_mk_eq_zero A T (⟨f, hf⟩ * b - a)).2 (by rw [map_sub, map_mul, hfw, sub_self])

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
