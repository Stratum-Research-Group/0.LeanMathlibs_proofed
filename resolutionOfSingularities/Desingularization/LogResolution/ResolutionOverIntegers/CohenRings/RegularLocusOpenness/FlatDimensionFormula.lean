import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatnessAndRelativePerfection
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity

namespace FlatMaximalIdeal

theorem map_maximalIdeal_eq {B : Type u} [CommRing B] [IsLocalRing B] (I : Ideal B) (hI : I ≤ maximalIdeal B) :
    ∃ _ : IsLocalRing (B ⧸ I), (maximalIdeal B).map (Ideal.Quotient.mk I) = maximalIdeal (B ⧸ I) := by
  have hne : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal B).ne_top (top_le_iff.mp (h ▸ hI))
  have : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne
  have : IsLocalRing (B ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  exact ⟨inferInstance, IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective⟩

end FlatMaximalIdeal

theorem ringKrullDim_eq_add_closedFiber_of_flat : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RingKrullDimEqAddClosedFiberOfFlat.{u} := by
  intro A B _ _ _ _ _ _ _ _ _
  set I : Ideal B := (maximalIdeal A).map (algebraMap A B) with hIdef
  have hI : I ≤ maximalIdeal B := IsLocalRing.map_maximalIdeal_le (algebraMap A B)
  obtain ⟨hloc, hmap⟩ := FlatMaximalIdeal.map_maximalIdeal_eq I hI
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (R := A) (S := B)
    (maximalIdeal A) (maximalIdeal B)
  rw [hmap] at h
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := B),
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A),
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := B ⧸ I), h]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
