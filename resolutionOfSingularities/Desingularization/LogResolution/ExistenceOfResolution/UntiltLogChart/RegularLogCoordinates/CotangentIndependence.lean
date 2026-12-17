import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLogCoordinateConditions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLogCoordinates.CotangentIndependence
section

open IsLocalRing Module

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLogCoordinates.linearIndependent_cotangent_of_span_eq_maximalIdeal {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {m : ℕ} (x : Fin m → R)
    (hx : ∀ i, x i ∈ maximalIdeal R) (hspan : maximalIdeal R = Ideal.span (Set.range x))
    (hdim : ringKrullDim R = m) :
    LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent ⟨x i, hx i⟩) := by
  set y : Fin m → maximalIdeal R := fun i => ⟨x i, hx i⟩ with hy
  have hyspan : Submodule.span R (Set.range y) = ⊤ := by
    apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact hspan.symm
  have hsp : Submodule.span (ResidueField R)
      (Set.range fun i => (maximalIdeal R).toCotangent (y i)) = ⊤ := by
    have key := (CotangentSpace.span_image_eq_top_iff (R := R) (s := Set.range y)).2 hyspan
    rwa [← Set.range_comp] at key
  apply linearIndependent_of_top_le_span_of_card_eq_finrank hsp.ge
  rw [Fintype.card_fin]
  apply le_antisymm
  · have h1 := ringKrullDim_le_spanFinrank_maximalIdeal R
    rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, hdim] at h1
    exact_mod_cast h1
  · have h2 := finrank_range_le_card (R := ResidueField R)
      (fun i => (maximalIdeal R).toCotangent (y i))
    rw [Set.finrank, hsp, finrank_top, Fintype.card_fin] at h2
    exact h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLogCoordinates.natCast_ne_zero {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] (M : Submonoid ℤ)
    [IsLocalization M k] (p : ℕ) (hp : p ≠ 0) : (p : K) ≠ 0 := by
  intro h
  have hk : (p : k) = 0 :=
    FaithfulSMul.algebraMap_injective k K (by rw [map_natCast, map_zero]; exact h)
  have hz : algebraMap ℤ k (p : ℤ) = 0 := by rw [map_natCast]; exact hk
  obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff M k _).1 hz
  have hc0 : (c : ℤ) = 0 := by
    rcases mul_eq_zero.1 hc with h' | h'
    · exact h'
    · exact absurd h' (by exact_mod_cast hp)
  have hu := IsLocalization.map_units k c
  rw [hc0, map_zero] at hu
  have h01 : (0 : k) = 1 := isUnit_zero_iff.1 hu
  have hK := congrArg (algebraMap k K) h01
  rw [map_zero, map_one] at hK
  exact zero_ne_one hK

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLogCoordinates.CotangentIndependence
