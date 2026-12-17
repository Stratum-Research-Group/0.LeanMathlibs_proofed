import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.FlatUnramifiedRegularity
universe u

open IsLocalRing

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isRegularLocalRing_of_flat_unramified {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    [IsRegularLocalRing R] [IsLocalRing S] [IsLocalHom φ] (hfl : φ.Flat) (hfu : φ.FormallyUnramified)
    (hft : φ.EssFiniteType) :
    IsRegularLocalRing S ∧ ringKrullDim S = ringKrullDim R ∧ (maximalIdeal R).map φ = maximalIdeal S := by
  algebraize [φ]
  have hlh : IsLocalHom (algebraMap R S) := ‹IsLocalHom φ›
  have hN : IsNoetherianRing S := Algebra.EssFiniteType.isNoetherianRing R S
  have hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S :=
    Algebra.FormallyUnramified.map_maximalIdeal
  have hge : ringKrullDim R ≤ ringKrullDim S := by
    rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim]
    have := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal R) (maximalIdeal S)
    exact_mod_cast (this ▸ le_self_add)
  have hsp : (maximalIdeal S).spanFinrank ≤ (maximalIdeal R).spanFinrank := by
    rw [← hm]
    exact Ideal.spanFinrank_map_le_of_fg _ (IsNoetherian.noetherian _)
  have hreg : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  have hle : ((maximalIdeal S).spanFinrank : WithBot ℕ∞) ≤ ringKrullDim R := by
    rw [← hreg]
    exact_mod_cast hsp
  refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (hle.trans hge), le_antisymm ?_ hge, hm⟩
  exact (ringKrullDim_le_spanFinrank_maximalIdeal S).trans hle

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.FlatUnramifiedRegularity
