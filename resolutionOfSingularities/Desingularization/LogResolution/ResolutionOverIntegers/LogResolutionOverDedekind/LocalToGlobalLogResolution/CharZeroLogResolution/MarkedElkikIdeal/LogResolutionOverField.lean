import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.CompleteIntersectionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.AdmissibleBlowupSequence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SimpleNormalCrossings.LogResolutionOverFFiniteField
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SimpleNormalCrossings.LocallyIrreducibleAfterBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SimpleNormalCrossings.LocallyIrreducibleOfSncAt
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SimpleNormalCrossings.SncAtIffSimpleNormalCrossings
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.StalkGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleAt
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.SncAtIsoStalkMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.HironakaSingleBlowup
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.LogResolutionOverField

open Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.FiniteFieldLogResolution

theorem logResolutionOverField_of_hironakaSingleBlowupCharZero (hSep : ExistsBlowupIsLocallyIrreducibleAt.{u}) (hKeep : IsLocallyIrreducibleAtOfBlowup.{u}) (hGS : IsLocallyIrreducibleAtOfIsSncAt.{u}) (hCl : IsSncAtIffIsSimpleNormalCrossingsAt.{u})
    (hH : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.HironakaSingleBlowupCharZero.{u}) (hLR : LogResolutionOfBoundaryCharZero.{u}) (hIC : IsInvertibleAtBlowupComp.{u}) (hGI : IsSncAtIffOfIsIsoStalkMap.{u}) (hIE : IsInvertibleAtIffIsEffectiveCartier.{u})
    (hExistsGeneralization : ExistsGeneralizationOfPrimeStalk.{u}) (hBL : StalkIsLocalizationOfGeneralization.{u}) (hBI : StalkIdealGeneralizationEqMap.{u}) (hBS : MemSupportIffStalkIdealNeTop.{u}) : LogResolutionOverFieldOfGoodOffSupport.{u} := by
  intro k _ _ Y f _ _ _ E hE ι _ dd hdd hgood
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian Y := {}
  obtain ⟨c, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨a1, W1, ρ1, hb1, hs1, hinv1, hsep1⟩ := hSep Y (E.support : Set Y) E.support.isClosed c
    (fun i => (dd (e.symm i)).support) (fun i y hy => hGS Y E ι dd y (hgood y hy) _)
  have hsepW1 : ∀ j (w : W1), IsLocallyIrreducibleAt W1 (ρ1.base ⁻¹' E.support) (ρ1.base ⁻¹' (dd j).support) w := by
    intro j w
    have := hsep1 (e j) w
    rwa [Equiv.symm_apply_apply] at this
  have : IsProper ρ1 := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb1
  have : IsLocallyNoetherian W1 := LocallyOfFiniteType.isLocallyNoetherian (ρ1 ≫ f)
  have : CompactSpace W1 := QuasiCompact.compactSpace_of_compactSpace (ρ1 ≫ f)
  have : IsNoetherian W1 := {}
  have hreg1 : ∀ w : W1, ρ1.base w ∉ E.support → IsRegularLocalRing (W1.presheaf.stalk w) :=
    fun w hw => isRegularLocalRing_of_isSncAt (isSncAt_comap_of_not_mem_support hGI hb1 E hs1 dd w hw (hgood _ hw))
  have : IsReduced W1 := isReduced_of_isRegularLocalRing_stalk_off_support (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.BlowupCompIsBlowup.isLocallyGeneratedByNonZeroDivisor_comap_of_isBlowupAlongIdealSheaf hb1 hE)
    (fun w hw => hreg1 w (fun h => hw ((mem_support_comap_iff E ρ1 w).2 h)))
  obtain ⟨a2, W2, ρ2, hs2, hb2, hreg2⟩ := hH k W1 (ρ1 ≫ f) inferInstance
  have hs2' : (a2.support : Set W1) ⊆ ρ1.base ⁻¹' E.support := fun w hw => by
    by_contra hc
    exact hs2 hw (hreg1 w hc)
  obtain ⟨K21, hb21, hs21⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.blowupCompIsBlowup Y W1 W2 ρ1 ρ2 a1 a2 hb1 hb2
  have hK21 : (K21.support : Set Y) ⊆ E.support := by
    intro y hy
    rcases hs21 hy with h | ⟨w, hw, rfl⟩
    · exact hs1 h
    · exact hs2' hw
  have : IsProper ρ2 := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb2
  have : IsLocallyNoetherian W2 := LocallyOfFiniteType.isLocallyNoetherian ((ρ2 ≫ ρ1) ≫ f)
  have hsep2 : ∀ j (w : W2), IsLocallyIrreducibleAt W2 ((ρ2 ≫ ρ1).base ⁻¹' E.support) ((ρ2 ≫ ρ1).base ⁻¹' (dd j).support) w :=
    fun j w => hKeep W1 W2 ρ2 a2 hb2 _ _ hs2' w (hsepW1 j _)
  have hB0 : IsClosed ((E.support : Set Y) ∪ ⋃ j, ((dd j).support : Set Y)) :=
    E.support.isClosed.union (isClosed_iUnion_of_finite fun j => (dd j).support.isClosed)
  obtain ⟨a3, W3, ρ3, hb3, hs3, hinv3, hsnc3⟩ := hLR k W2 ((ρ2 ≫ ρ1) ≫ f) hreg2
    ((ρ2 ≫ ρ1).base ⁻¹' ((E.support : Set Y) ∪ ⋃ j, ((dd j).support : Set Y))) ((ρ2 ≫ ρ1).base ⁻¹' E.support)
    (hB0.preimage (ρ2 ≫ ρ1).continuous) (E.support.isClosed.preimage (ρ2 ≫ ρ1).continuous)
    (Set.preimage_mono Set.subset_union_left)
    (interior_preimage_support_eq_empty hExistsGeneralization hBL hBI hBS hIE hGI E hE dd hgood hb21 hK21 hreg2)
    (fun x hx => (isSncAt_comap_iff_isSimpleNormalCrossingsAt_preimage hCl hIE hGI E hE dd hdd hgood hb21 hK21 x (fun j => hsep2 j x)).1
      (isSncAt_comap_of_not_mem_support hGI hb21 E hK21 dd x hx (hgood _ hx)))
  have : IsProper ρ3 := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb3
  have : IsLocallyNoetherian W3 := LocallyOfFiniteType.isLocallyNoetherian (ρ3 ≫ (ρ2 ≫ ρ1) ≫ f)
  obtain ⟨K32, hb32, hs32⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.blowupCompIsBlowup W1 W2 W3 ρ2 ρ3 a2 a3 hb2 hb3
  have hK32 : (K32.support : Set W1) ⊆ ρ1.base ⁻¹' E.support := by
    intro w hw
    rcases hs32 hw with h | ⟨w2, hw2, rfl⟩
    · exact hs2' h
    · exact hs3 hw2
  obtain ⟨K, hbK, hsK⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.blowupCompIsBlowup Y W1 W3 ρ1 (ρ3 ≫ ρ2) a1 K32 hb1 hb32
  have hK : (K.support : Set Y) ⊆ E.support := by
    intro y hy
    rcases hsK hy with h | ⟨w, hw, rfl⟩
    · exact hs1 h
    · exact hK32 hw
  refine ⟨K, W3, (ρ3 ≫ ρ2) ≫ ρ1, hbK, hK, ?_, ?_⟩
  · intro y hy
    have hy1 : y ∉ a1.support := hinv1 y (fun i => hGS Y E ι dd y hy _)
    refine hIC Y W1 W3 ρ1 (ρ3 ≫ ρ2) a1 K K32 hb1 hb32 hbK y (isInvertibleAt_of_not_mem_support hBS _ _ hy1) ?_
    rintro w rfl
    have i1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ResolvesByBlowupOfLocalResolution.isIso_stalkMap_off_center hb1 w hy1
    have hwreg : IsRegularLocalRing (W1.presheaf.stalk w) :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ResolvesByBlowupOfLocalResolution.isRegularLocalRing_of_isIso ρ1 w (isRegularLocalRing_of_isSncAt hy)
    have hw2 : w ∉ a2.support := fun h => hs2 h hwreg
    refine hIC W1 W2 W3 ρ2 ρ3 a2 K32 a3 hb2 hb3 hb32 w (isInvertibleAt_of_not_mem_support hBS _ _ hw2) ?_
    rintro w2 rfl
    apply hinv3 w2
    have i2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ResolvesByBlowupOfLocalResolution.isIso_stalkMap_off_center hb2 w2 hw2
    have i21 : IsIso ((ρ2 ≫ ρ1).stalkMap w2) := by
      rw [Scheme.Hom.stalkMap_comp]; exact IsIso.comp_isIso' i1 i2
    exact (isSncAt_comap_iff_isSimpleNormalCrossingsAt_preimage hCl hIE hGI E hE dd hdd hgood hb21 hK21 w2 (fun j => hsep2 j w2)).1
      (((hGI W2 Y (ρ2 ≫ ρ1) w2 i21).1 E ι dd).2 hy)
  · intro w _
    have hsep3 : ∀ j, IsLocallyIrreducibleAt W3 (((ρ3 ≫ ρ2) ≫ ρ1).base ⁻¹' E.support)
        (((ρ3 ≫ ρ2) ≫ ρ1).base ⁻¹' (dd j).support) w :=
      fun j => hKeep W2 W3 ρ3 a3 hb3 _ _ hs3 w (hsep2 j _)
    exact (isSncAt_comap_iff_isSimpleNormalCrossingsAt_preimage hCl hIE hGI E hE dd hdd hgood hbK hK w hsep3).2 (hsnc3 w)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.LogResolutionOverField

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

theorem logResolutionOverField_of_logResolutionOfBoundaryCharZero (hL : LogResolutionOfBoundaryCharZero.{u}) : LogResolutionOverFieldOfGoodOffSupport.{u} :=
  LogResolutionOverField.logResolutionOverField_of_hironakaSingleBlowupCharZero existsBlowupIsLocallyIrreducibleAt isLocallyIrreducibleAtOfBlowup (isLocallyIrreducibleAtOfIsSncAt existsGeneralizationOfPrimeStalk stalkIdealGeneralizationEqMap memSupportIffStalkIdealNeTop) (isSncAtIffIsSimpleNormalCrossingsAt existsGeneralizationOfPrimeStalk stalkIdealGeneralizationEqMap memSupportIffStalkIdealNeTop) Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.hironakaSingleBlowupCharZero hL
    isInvertibleAt_blowup_comp isSncAt_iff_of_isIso_stalkMap isInvertibleAt_iff_isEffectiveCartier existsGeneralizationOfPrimeStalk stalkIsLocalizationOfGeneralization stalkIdealGeneralizationEqMap memSupportIffStalkIdealNeTop

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
