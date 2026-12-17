import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.AdmissibleSequencePropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.StrictNormalCrossingsLocus.OpenStrictNormalCrossingsLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentFields.QuasiExcellentField
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.RegularLocalRingNormalCrossings
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace SimpleNormalCrossingsDivisorAt

theorem mem_iff_forall_not_isUnit_germ {X : Scheme.{u}} (B : TopologicalSpace.Closeds X) (V : X.affineOpens) (y : X) (hy : y ∈ V.1) :
    y ∈ (B : Set X) ↔ ∀ b ∈ (Scheme.IdealSheafData.vanishingIdeal B).ideal V,
      ¬ IsUnit ((X.presheaf.germ V.1 y hy).hom b) := by
  have h0 : y ∈ (B : Set X) ↔ y ∈ (Scheme.IdealSheafData.vanishingIdeal B).support := by
    rw [← SetLike.mem_coe (p := (Scheme.IdealSheafData.vanishingIdeal B).support),
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rw [h0, Scheme.IdealSheafData.mem_support_iff_of_mem (U := V) hy, Scheme.mem_zeroLocus_iff]
  refine forall₂_congr fun b _ => ?_
  rw [Scheme.mem_basicOpen X b y hy]

theorem isSimpleNormalCrossingsAt_iff_isStrictNormalCrossingsDivisorAt {X : Scheme.{u}} [IsLocallyNoetherian X] (B : TopologicalSpace.Closeds X) (x : X) :
    IsSimpleNormalCrossingsAt X (B : Set X) x ↔ AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal B) x := by
  classical
  constructor
  · rintro ⟨hreg, m, z, S, hspan, hdim, hD⟩
    have := hreg
    rw [StrictNormalCrossingsReduction.StalkRingEquiv.isStrictNormalCrossingsDivisorAt_iff_stalk]
    refine ⟨hreg, m, z, S, ⟨hspan, hdim.symm⟩, ?_⟩
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    let V' : X.affineOpens := ⟨V, hV⟩
    rw [LocalToGlobalStrictNormalCrossings.stalkIdeal_eq_map_germ _ V' x hxV]
    have hI : ((Scheme.IdealSheafData.vanishingIdeal B).ideal V').radical =
        (Scheme.IdealSheafData.vanishingIdeal B).ideal V' := by
      have h1 : (Scheme.IdealSheafData.vanishingIdeal B).radical =
          Scheme.IdealSheafData.vanishingIdeal B := by
        have h2 : (Scheme.IdealSheafData.vanishingIdeal B).support = B :=
          SetLike.coe_injective (Scheme.IdealSheafData.coe_support_vanishingIdeal B)
        rw [← Scheme.IdealSheafData.vanishingIdeal_support, h2]
      conv_rhs => rw [← h1]
      rfl
    refine Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels.RegularLocalStalks.map_germ_eq_span_singleton_of_radical_eq hV hxV _ hI _ ?_
      (Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels.RegularLocalStalks.radical_span_prod_eq_of_span_eq_maximalIdeal z hspan hdim S)
    intro y h hy
    rw [← mem_iff_forall_not_isUnit_germ B V' y hy, ← not_iff_not, not_not]
    exact hD y h
  · rintro ⟨hreg, U, hx, n, f, J, hf, hD⟩
    refine ⟨hreg, n, _, J, hf.1, hf.2.symm, ?_⟩
    intro x' h
    have hx' : x' ∈ U.1 := h.mem_open U.1.2 hx
    have e1 : X.presheaf.stalkSpecializes h (∏ i ∈ J, X.presheaf.germ U.1 x hx (f i)) =
        X.presheaf.germ U.1 x' hx' (∏ i ∈ J, f i) := by
      rw [← map_prod]
      exact TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _
    rw [e1, mem_iff_forall_not_isUnit_germ B U x' hx', hD]
    constructor
    · intro H
      by_contra hu
      refine H fun b hb hbu => hu ?_
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
      rw [map_mul] at hbu
      exact isUnit_of_mul_isUnit_right hbu
    · intro hu H
      exact H _ (Ideal.mem_span_singleton_self _) hu

end SimpleNormalCrossingsDivisorAt

theorem isOpenSncPairLocus : IsOpenSncPairLocus.{u} := by
  intro k _ _ X p _ _ _ D hD
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have hJ : CohenRingPBasis.CohenStructureAndGRings.HasOpenRegularLocusOfFiniteType k := CohenRingPBasis.GenericRegularityOfFields.hasOpenRegularLocusOfFiniteType_of_hasGenericRegularity k (CohenRingPBasis.GenericRegularityOfFields.hasGenericRegularity_of_perfectField k)
  have hO := StrictNormalCrossingsLocusOpen.isOpen_setOf_isStrictNormalCrossingsDivisorAt k hJ p (Scheme.IdealSheafData.vanishingIdeal ⟨D, hD⟩)
  have hE : {x | IsSimpleNormalCrossingsAt X D x} =
      {x : X | AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal ⟨D, hD⟩) x} := by
    ext x
    exact SimpleNormalCrossingsDivisorAt.isSimpleNormalCrossingsAt_iff_isStrictNormalCrossingsDivisorAt ⟨D, hD⟩ x
  rw [hE]
  exact hO

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
