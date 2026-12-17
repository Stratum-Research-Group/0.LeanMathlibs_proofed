import LargeCharacteristic.CharZero.Excellent
import LargeCharacteristic.CharZero.FieldExcellent

noncomputable section

universe u

open AlgebraicGeometry

namespace LargeCharacteristic.CharZero

private theorem stageInvariant_excLocal_of_eftLocal {k : Type u} [Field k] [CharZero k] {d : ℕ}
    {O : Type u} [CommRing O] [Algebra k O] (h : EFTLocal k d O) : Excellent.ExcLocal k d O := by
  have := h.essFiniteType
  have hA : IsExcellentRing (Algebra.EssFiniteType.subalgebra k O) :=
    isExcellentRing_of_finiteType_field (k := k)
  exact ⟨h.isLocalRing, h.isDomain,
    Excellent.isExcellentRing_localization (Algebra.EssFiniteType.submonoid k O) O hA, h.dim_le,
    h.infinite_field⟩

theorem nonempty_stageInvariant_of_excStageInvariant (d : ℕ) (k : Type u) [Field k] [CharZero k]
    (SI : Excellent.ExcStageInvariant k d) : Nonempty (StageInvariant k d) := by
  exact ⟨{
    mu := SI.mu
    inv := SI.inv
    ideal := SI.ideal
    centre := SI.centre
    den := SI.den
    den_pos := SI.den_pos
    one_le_mu := by
      intro O _ _ h
      exact SI.one_le_mu O (stageInvariant_excLocal_of_eftLocal h)
    centre_isPrime := by
      intro O _ _ h
      exact SI.centre_isPrime O (stageInvariant_excLocal_of_eftLocal h)
    ideal_primary := by
      intro O _ _ h
      exact SI.ideal_primary O (stageInvariant_excLocal_of_eftLocal h)
    map_algEquiv := by
      intro O O' _ _ _ _ φ h
      exact SI.map_algEquiv O O' φ (stageInvariant_excLocal_of_eftLocal h)
    delta := by
      intro O _ _ h y _
      exact SI.delta O (stageInvariant_excLocal_of_eftLocal h) y
    reg := by
      intro O _ _ h
      exact SI.reg O (stageInvariant_excLocal_of_eftLocal h)
    sep := by
      intro O _ _ _ h P _ hP
      exact SI.sep O (stageInvariant_excLocal_of_eftLocal h) P hP
    lift := by
      intro O _ _ _ h
      exact SI.lift O (stageInvariant_excLocal_of_eftLocal h)
    den_spec := by
      intro O _ _ _ h
      exact SI.den_spec O (stageInvariant_excLocal_of_eftLocal h)
    gen := by
      intro B _ _ hB q _ hq
      have := hB
      obtain ⟨g, hg, H⟩ := SI.gen B (isExcellentRing_of_finiteType_field (k := k)) q (stageInvariant_excLocal_of_eftLocal hq)
      exact ⟨g, hg, fun z _ hqz hgz hz => H z hqz hgz (stageInvariant_excLocal_of_eftLocal hz)⟩
    vertex := by
      intro O _ _ _ h
      exact SI.vertex O (stageInvariant_excLocal_of_eftLocal h)
    acc := by
      intro μ₀ s hs hmono
      refine SI.acc μ₀ s (fun n => ?_) hmono
      obtain ⟨O, i₁, i₂, h, h₁, h₂⟩ := hs n
      exact ⟨O, i₁, i₂, stageInvariant_excLocal_of_eftLocal h, h₁, h₂⟩ }⟩

theorem nonempty_stageInvariant (d : ℕ) (k : Type u) [Field k] [CharZero k] :
    Nonempty (StageInvariant k d) := by
  obtain ⟨SI⟩ := nonempty_excStageInvariant d k
  exact nonempty_stageInvariant_of_excStageInvariant d k SI

end LargeCharacteristic.CharZero

end
