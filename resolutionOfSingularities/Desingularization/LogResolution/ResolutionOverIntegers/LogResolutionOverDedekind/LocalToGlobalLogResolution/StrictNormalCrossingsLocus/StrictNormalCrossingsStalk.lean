import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.StrictNormalCrossingsLocus.StrictNormalCrossingsFamilies
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StalkIdealCartier
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.NormalCrossingsAtOfFamilyAt
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.NormalCrossingsFamilyAtBaseChange
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction.StalkRingEquiv

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

def IsStrictNormalCrossingsLocalIdeal (R : Type u) [CommRing R] [IsLocalRing R] (I : Ideal R) : Prop :=
  IsRegularLocalRing R ∧ ∃ (n : ℕ) (r : Fin n → R) (J : Finset (Fin n)),
    Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R n r ∧ I = Ideal.span {∏ i ∈ J, r i}

theorem isRegularParameterSystem_map_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) (v : Fin n → R)
    (hv : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R n v) :
    Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem S n (fun i => e (v i)) := by
  refine ⟨?_, ?_⟩
  · rw [show (Set.range fun i => e (v i)) = (e : R →+* S) '' Set.range v from
      (Set.range_comp _ _), ← Ideal.map_span, hv.1]
    exact IsLocalRing.map_ringEquiv_maximalIdeal e
  · rw [hv.2]
    exact ringKrullDim_eq_of_ringEquiv e

theorem isStrictNormalCrossingsLocalIdeal_map_ringEquiv {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    (e : R ≃+* S) (I : Ideal R) (h : IsStrictNormalCrossingsLocalIdeal R I) : IsStrictNormalCrossingsLocalIdeal S (I.map (e : R →+* S)) := by
  obtain ⟨hreg, n, r, J, hr, hI⟩ := h
  have := hreg
  refine ⟨IsRegularLocalRing.of_ringEquiv e, n, fun i => e (r i), J, isRegularParameterSystem_map_ringEquiv e n r hr, ?_⟩
  rw [hI, Ideal.map_span, Set.image_singleton, map_prod]
  rfl

theorem radical_map_ringEquiv_of_radical_eq {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) (I : Ideal R)
    (hI : I.radical = I) : (I.map (e : R →+* S)).radical = I.map (e : R →+* S) := by
  rw [Ideal.map_comap_of_equiv, ← Ideal.comap_radical, hI]

theorem map_symm_map {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) (I : Ideal R) :
    (I.map (e : R →+* S)).map (e.symm : S →+* R) = I :=
  Ideal.map_of_equiv (I := I) e

theorem isStrictNormalCrossingsDivisorAt_iff_stalk {Y : Scheme.{u}} [IsLocallyNoetherian Y] (D : Y.IdealSheafData) (y : Y) :
    AdmissibleModification.IsStrictNormalCrossingsDivisorAt D y ↔ IsStrictNormalCrossingsLocalIdeal (Y.presheaf.stalk y) (stalkIdeal D y) := by
  constructor
  · rintro ⟨hreg, U, hy, n, f, J, hf, hD⟩
    refine ⟨hreg, n, _, J, hf, ?_⟩
    rw [LocalToGlobalStrictNormalCrossings.stalkIdeal_eq_map_germ D U y hy, hD, Ideal.map_span, Set.image_singleton, map_prod]
  · rintro ⟨hreg, n, r, J, hr, hD⟩
    exact AdmissibleModification.StrictNormalCrossingsCartier.isStrictNormalCrossingsDivisorAt_of_stalkIdeal_eq_span_prod D y hreg n r J hr
      (by rw [← RegularParameterDescent.stalkIdeal_eq_hironakaStalkIdeal]; exact hD)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction.StalkRingEquiv

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction.StalkRingEquiv

theorem strictNormalCrossingsAtIffOfIsIsoStalkMap : StrictNormalCrossingsAtIffOfIsIsoStalkMap.{u} := by
  intro Y X _ _ h B y hiso
  let e : X.presheaf.stalk (h.base y) ≃+* Y.presheaf.stalk y :=
    (asIso (h.stalkMap y)).commRingCatIsoToRingEquiv
  have hI : stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds h B)) y =
      (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal B) (h.base y)).map (e : _ →+* _) := by
    rw [RegularParameterDescent.stalkIdeal_vanishingIdeal_preimageCloseds]
    exact radical_map_ringEquiv_of_radical_eq e _ (RegularParameterDescent.stalkIdeal_vanishingIdeal_radical B _)
  rw [isStrictNormalCrossingsDivisorAt_iff_stalk, isStrictNormalCrossingsDivisorAt_iff_stalk, hI]
  refine ⟨fun H => ?_, isStrictNormalCrossingsLocalIdeal_map_ringEquiv e _⟩
  have H' := isStrictNormalCrossingsLocalIdeal_map_ringEquiv e.symm _ H
  rwa [map_symm_map] at H'

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction
