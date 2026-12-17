import Desingularization.HahnEmbedding.ConnectedSubgroupCommutator
import Desingularization.HahnEmbedding.NilpotencyCriteria

open Set
open scoped commutatorElement

namespace Desingularization.AbsorbingWords

open Desingularization.AbsorbingWords.ConnectedSubgroups

universe u v w

theorem nilpotent_of_solvable_primePow_exponent : NilpotentOfSolvablePrimePowExponent.{u, v, w} := by
  intro κ Γ _ _ M hG G _ _ n hF p m hp H hH hsol hexp
  have hc : ∀ j, IsConnected Γ M (H.lowerCentralSeries j) := fun j => by
    induction j with
    | zero => exact hH
    | succ j ih => exact isConnected_commutator hG hF ih H
  obtain ⟨_, ⟨j, rfl⟩, hm⟩ := exists_minimal_of_isConnected hG hF (S := range H.lowerCentralSeries)
    (by rintro _ ⟨j, rfl⟩; exact hc j) (range_nonempty _)
  have e := hm _ ⟨j + 1, rfl⟩ (H.lowerCentralSeries_antitone (Nat.le_succ j))
  have inj := H.subtype_injective
  have em := H.top_subtype_lowerCentralSeries
  refine Subgroup.nilpotent_iff_lowerCentralSeries.2 ⟨j, eq_bot_of_le_commutator_top (m := m) hp
    (fun q => Subtype.ext (hexp q q.2)) _ ?_ fun D => ?_⟩
  · rw [← Subgroup.lowerCentralSeries_succ, ← Subgroup.map_le_map_iff_of_injective inj, em, em, e]
  · obtain ⟨s, fs, hs, hle⟩ := exists_finite_commutator_le_closure hG hF (hc j) (D.map H.subtype)
    refine ⟨H.subtype ⁻¹' s, fs.preimage inj.injOn, fun b hb => ?_, ?_⟩
    · obtain ⟨c, hc, ec⟩ := hs hb
      exact inj ec ▸ hc
    · rw [← Subgroup.map_le_map_iff_of_injective inj, Subgroup.map_commutator, em,
        MonoidHom.map_closure]
      refine hle.trans (Subgroup.closure_mono ?_)
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [← em] at ha
      obtain ⟨a, ha, rfl⟩ := ha
      obtain ⟨b, -, rfl⟩ := hs hb
      exact ⟨_, ⟨a, ha, b, hb, rfl⟩, map_commutatorElement _ a b⟩

end Desingularization.AbsorbingWords
