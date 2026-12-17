import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.SncOfNormalCrossingsPosition
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleAtComap
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.SmoothRegular
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace SncResolutionDimensionZero

theorem isSncIdealFamily_top_of_isField {O : Type u} [CommRing O] [IsLocalRing O] (hreg : IsRegularLocalRing O) (hF : IsField O)
    {ι : Type} (H : ι → Ideal O) (hH : ∀ j, H j = ⊤) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsSncIdealFamily O ⊤ H := by
  have hz : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem O 0 (Fin.elim0 : Fin 0 → O) := by
    refine ⟨?_, ?_⟩
    · rw [(IsLocalRing.isField_iff_maximalIdeal_eq.mp hF)]
      simp
    · rw [ringKrullDim_eq_zero_of_isField hF]
      rfl
  exact CoordinateSncFamily.isSncIdealFamily_of_isRegularParameterSystem hreg _ hz H (fun _ => none) (fun j _ => hH j) (fun j k h => by simp at h)
    (fun j j' k h => by simp at h)

theorem eq_top_of_isInvertibleIdeal_of_isField {O : Type u} [CommRing O] (hF : IsField O) (I : Ideal O) (h : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsInvertibleIdeal O I) : I = ⊤ := by
  obtain ⟨f, hf, rfl⟩ := h
  have : Nontrivial O := hF.nontrivial
  obtain ⟨g, hg⟩ := hF.mul_inv_cancel (nonZeroDivisors.ne_zero hf)
  exact Ideal.span_singleton_eq_top.mpr (IsUnit.of_mul_eq_one g hg)

theorem isInvertibleAt_of_isLocallyGeneratedByNonZeroDivisor {X : Scheme.{u}} (a : X.IdealSheafData) (h : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor a) (x : X) :
    Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsInvertibleAt a x := by
  obtain ⟨U, f, hx, hf, hU⟩ := h x
  exact Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.InvertibleIdealPullback.isInvertibleAt_of_eq_span_nonZeroDivisor a U f hf hU x hx

theorem isSimpleNormalCrossingsBoundaryAt_of_krullDim_le_zero {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (hd : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ ((0 : ℕ) : WithBot ℕ∞)) {ι : Type} (B : ι → X.IdealSheafData)
    (hB : ∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (B i)) (w : X) : IsSimpleNormalCrossingsBoundaryAt B [] w := by
  have hreg : IsRegularLocalRing (X.presheaf.stalk w) := Desingularization.LogResolution.CharZeroEmbeddedResolution.isRegularLocalRing_stalk_of_smooth p w
  have : IsDomain (X.presheaf.stalk w) := Desingularization.LogResolution.CharZeroEmbeddedResolution.isDomain_stalk_of_smooth p w
  have : Ring.KrullDimLE 0 (X.presheaf.stalk w) := Ring.krullDimLE_iff.mpr (hd w)
  have hF : IsField (X.presheaf.stalk w) := Ring.KrullDimLE.isField_of_isDomain
  have htop : stalkIdeal (⊤ : X.IdealSheafData) w = ⊤ := by
    by_contra hn
    have h2 := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.memSupportIffStalkIdealNeTop X ⊤ w).mpr hn
    rw [Scheme.IdealSheafData.support_top] at h2
    exact h2
  show Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsSncIdealFamily _ (stalkIdeal ⊤ w) _
  rw [htop]
  refine isSncIdealFamily_top_of_isField hreg hF _ ?_
  rintro (i | j)
  · exact eq_top_of_isInvertibleIdeal_of_isField hF _ (isInvertibleAt_of_isLocallyGeneratedByNonZeroDivisor (B i) (hB i) w)
  · exact absurd j.2 (by simp)

end SncResolutionDimensionZero

theorem sncResolutionOfDivisorsInDimZero : SncResolutionOfDivisorsInDimZero.{u} := by
  intro k _ _ X p _ _ _ hd ι _ B hB
  exact ⟨BlowupSequenceState.initial B [], Relation.ReflTransGen.refl, fun w => SncResolutionDimensionZero.isSimpleNormalCrossingsBoundaryAt_of_krullDim_le_zero p hd B hB w⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
