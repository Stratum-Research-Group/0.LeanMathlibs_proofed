import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.StrictNormalCrossings.RegularSystemOfParameters

theorem linearIndependent_toCotangent_of_span_eq_maximalIdeal {R : Type*} [CommRing R] [IsRegularLocalRing R] {m : ℕ} (z : Fin m → R)
    (hspan : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = m)
    (hx : ∀ i, z i ∈ maximalIdeal R) :
    LinearIndependent (ResidueField R)
      (fun i => (maximalIdeal R).toCotangent ⟨z i, hx i⟩ : Fin m → CotangentSpace R) := by
  have hs : Submodule.span R (Set.range fun i => (⟨z i, hx i⟩ : maximalIdeal R)) = ⊤ := by
    apply Submodule.map_injective_of_injective (Submodule.injective_subtype (maximalIdeal R))
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact hspan
  have ht := (CotangentSpace.span_image_eq_top_iff (R := R)).2 hs
  rw [← Set.range_comp] at ht
  apply linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq ht.symm)
  have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace (R := R)).1 inferInstance
  rw [hdim] at h1
  rw [Fintype.card_fin]
  exact_mod_cast h1.symm

end Desingularization.LogResolution.ExistenceOfResolution.StrictNormalCrossings.RegularSystemOfParameters
