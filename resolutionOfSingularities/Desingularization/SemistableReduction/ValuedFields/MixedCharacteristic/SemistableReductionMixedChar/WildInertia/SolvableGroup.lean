import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.WildInertia.SemistableReductionAlongTowers
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.FieldTowers

theorem comm_of_prime_index (A : Type*) [CommGroup A] [Finite A] [Nontrivial A] :
    ∃ N : Subgroup A, N.index.Prime := by
  obtain ⟨N, hN⟩ : ∃ N : Subgroup A, IsCoatom N := by
    obtain ⟨N, hN, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup A)).resolve_left bot_ne_top
    exact ⟨N, hN⟩
  refine ⟨N, ?_⟩
  have hnt : Nontrivial (A ⧸ N) := by
    rw [← not_subsingleton_iff_nontrivial, QuotientGroup.subsingleton_iff]
    exact hN.1
  have hs : IsSimpleGroup (A ⧸ N) := by
    refine ⟨fun H _ => ?_⟩
    have hle : N ≤ H.comap (QuotientGroup.mk' N) := by
      intro x hx
      rw [Subgroup.mem_comap]
      have : QuotientGroup.mk' N x = 1 := (QuotientGroup.eq_one_iff x).2 hx
      rw [this]
      exact H.one_mem
    have hm : (H.comap (QuotientGroup.mk' N)).map (QuotientGroup.mk' N) = H :=
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) H
    rcases eq_or_lt_of_le hle with h | h
    · left
      rw [← hm, ← h]
      exact (Subgroup.map_eq_bot_iff _).2 (by rw [QuotientGroup.ker_mk'])
    · right
      rw [← hm, hN.2 _ h, ← MonoidHom.range_eq_map]
      exact MonoidHom.range_eq_top.2 (QuotientGroup.mk'_surjective N)
  exact hs.prime_card

theorem isSolvable_of_prime_index (G : Type*) [Group G] [Finite G] [Group.IsSolvable G] [Nontrivial G] :
    ∃ N : Subgroup G, N.Normal ∧ N.index.Prime := by
  have hlt := Group.IsSolvable.commutator_lt_top_of_nontrivial G
  have : Nontrivial (Group.Abelianization G) := by
    rw [← not_subsingleton_iff_nontrivial]
    unfold Group.Abelianization
    rw [QuotientGroup.subsingleton_iff]
    exact hlt.ne
  obtain ⟨N, hN⟩ := comm_of_prime_index (Group.Abelianization G)
  refine ⟨N.comap Group.Abelianization.of, inferInstance, ?_⟩
  rw [Subgroup.index_comap_of_surjective]
  · exact hN
  · exact QuotientGroup.mk'_surjective _

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.FieldTowers
