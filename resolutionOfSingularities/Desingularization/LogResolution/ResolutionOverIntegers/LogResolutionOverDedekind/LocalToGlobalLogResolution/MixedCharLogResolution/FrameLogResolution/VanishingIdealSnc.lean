import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SncBoundaryTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncBoundaryTransfer

theorem isPartOfRegularSystemOfParameters_of_span_eq {R : Type*} [CommRing R] [IsRegularLocalRing R] {m : ℕ} (z : Fin m → R)
    (hspan : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = m) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters z := by
  have hzm : ∀ i, z i ∈ maximalIdeal R := fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  refine ⟨hzm, ?_⟩
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · have h1 : Submodule.span R (Set.range (fun i => (⟨z i, hzm i⟩ : maximalIdeal R))) = ⊤ := by
      apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
      exact hspan
    have h2 := (IsLocalRing.CotangentSpace.span_image_eq_top_iff (R := R)).2 h1
    rw [← Set.range_comp] at h2
    exact h2.ge
  · rw [Fintype.card_fin]
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace (R := R)).1 inferInstance
    rw [hdim] at h
    exact_mod_cast h.symm

theorem isPartOfRegularSystemOfParameters_comp_injective {R : Type*} [CommRing R] [IsLocalRing R] {s t : ℕ} (x : Fin s → R)
    (hx : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x) (j : Fin t → Fin s) (hj : Function.Injective j) :
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun l => x (j l)) :=
  ⟨fun l => hx.1 (j l), hx.2.comp j hj⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncBoundaryTransfer
