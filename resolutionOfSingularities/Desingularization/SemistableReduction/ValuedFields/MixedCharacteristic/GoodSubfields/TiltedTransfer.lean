import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.UniversalReductionProperties
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications

def CenterTransformForAll : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun _ k _ Ω _ _ w => HasTransfer k Ω w

theorem forall_of_tilt (hTiltedTransfer : tiltedTransfer.{u}) : CenterTransformForAll.{u} := by
  intro p _ k _ _ Ω _ _ _ w hc hG hp
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have : Tilting.MixedCharValuedField p w :=
    ⟨hp, by rw [Ne, Valuation.zero_iff]; exact_mod_cast (Fact.out : p.Prime).ne_zero, hc⟩
  exact hTiltedTransfer p k Ω w hG

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isAbhyankar_of (hThin : IsNarrow k Ω w) (hTiltedTransfer : HasTransfer k Ω w) (h0 : HasInitialReduction k Ω w) (hH : LocalUniformization.IsHenselizationInvariant k Ω w) : LocalUniformization.AbhyankarInequality k Ω w := by
  intro K hK hc
  have hth : IsBroad w K := by
    by_contra h
    exact hc (hThin K hK h).1
  obtain ⟨K', C, hK', hh, ht, hrs⟩ := hTiltedTransfer K hK hth
  have hc0 : C.c = 0 := by
    by_contra hne
    apply hc
    unfold LocalUniformization.HasPositiveCorank
    rw [← ht, ← C.dim_eq, ← hrs.1, ← hrs.2, ← C.r_eq, ← C.s_eq]
    exact_mod_cast (by omega : C.r + C.s < C.r + C.c + C.s)
  exact hH K' K hK' hK hh (h0 K' C hK' hc0)

theorem isTame_of (hThin : IsNarrow k Ω w) (hTiltedTransfer : HasTransfer k Ω w) (hD : HasDescent k Ω w) (n : ℕ) : LocalUniformization.TowerLocalUniformization k Ω w n := by
  intro K hK _ hc
  by_cases hth : IsBroad w K
  · obtain ⟨K', C, hK', hh, ht, hrs⟩ := hTiltedTransfer K hK hth
    have hc0 : 0 < C.c := by
      unfold LocalUniformization.HasPositiveCorank at hc
      rw [← ht, ← C.dim_eq, ← hrs.1, ← hrs.2, ← C.r_eq, ← C.s_eq] at hc
      have : C.r + C.s < C.r + C.c + C.s := by exact_mod_cast hc
      omega
    obtain ⟨l, T, h1, h2, h3, h4, h5⟩ := hD K' C hK' hc0
    exact ⟨l, T, h1, h2.trans ht, h3.trans hh, h4.trans hrs.1, h5.trans hrs.2⟩
  · exact (hThin K hK hth).2

end

theorem localUniformizationMonomialDenominatorsMixedChar_of_tiltedTransfer (hMS : AllHaveSemistableModel.{u}) (hThin : AllNarrow.{u}) (hD : UniversalDescent.{u}) (h0 : UniversalInitialReduction.{u}) (hH : HenselizationInvertible.{u})
    (hTiltedTransfer : tiltedTransfer.{u}) : type_of% (localUniformizationMonomialDenominatorsMixedChar_of_localUniformization hMS
      (by
        intro p _ k _ _ Ω _ _ _ w hc hG hp
        exact isAbhyankar_of (hThin p k Ω w hc hG hp) (forall_of_tilt hTiltedTransfer p k Ω w hc hG hp)
          (h0 p k Ω w hc hG hp) (hH p k Ω w hc hG hp))
      (by
        intro p _ k _ _ Ω _ _ _ w hc hG hp n
        exact isTame_of (hThin p k Ω w hc hG hp) (forall_of_tilt hTiltedTransfer p k Ω w hc hG hp)
          (hD p k Ω w hc hG hp) n)) := by
  have hC := forall_of_tilt hTiltedTransfer
  refine localUniformizationMonomialDenominatorsMixedChar_of_localUniformization hMS ?_ ?_
  · intro p _ k _ _ Ω _ _ _ w hc hG hp
    exact isAbhyankar_of (hThin p k Ω w hc hG hp) (hC p k Ω w hc hG hp) (h0 p k Ω w hc hG hp) (hH p k Ω w hc hG hp)
  · intro p _ k _ _ Ω _ _ _ w hc hG hp n
    exact isTame_of (hThin p k Ω w hc hG hp) (hC p k Ω w hc hG hp) (hD p k Ω w hc hG hp) n

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications
