import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionByDimension.SncBoundaryOfRegularSubscheme
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionByDimension.SncBoundarySubfamily
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.SmoothOfRegular
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.SmoothRegular
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

open Classical

namespace SncBoundaryOfRegularSubscheme

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

theorem mul_le_right {X : Scheme.{u}} (I J : X.IdealSheafData) : I * J ≤ I := by
  intro U
  exact Ideal.mul_le_left (I := I.ideal U) (J := J.ideal U)

theorem isSimpleNormalCrossingsBoundaryAt_comap_iff_of_isIso_stalkMap {W Y : Scheme.{u}} (ρ : W ⟶ Y) (w : W) (h : IsIso (ρ.stalkMap w)) {κ : Type} (M : κ → Y.IdealSheafData) :
    IsSimpleNormalCrossingsBoundaryAt (fun c => (M c).comap ρ) [] w ↔ IsSimpleNormalCrossingsBoundaryAt M [] (ρ.base w) := by
  rw [isSimpleNormalCrossingsBoundaryAt_nil_iff, isSimpleNormalCrossingsBoundaryAt_nil_iff]
  have h1 := (isSncAt_iff_of_isIso_stalkMap W Y ρ w h).1 ⊤ κ M
  unfold IsSncAt comapFamily at h1
  rw [Scheme.IdealSheafData.comap_top, PrincipalizationInvariant.stalkIdeal_top, PrincipalizationInvariant.stalkIdeal_top] at h1
  exact h1

theorem isSimpleNormalCrossingsBoundaryAt_strictTransformReduced_sumElim (hPr : AdmissibleSequencePrimeDivisorTransform.{u}) {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p] (P : X.IdealSheafData) {κ : Type} (Q : κ → X.IdealSheafData)
    (hP : IsReducedPrimeDivisor P) (hQ : ∀ j, IsReducedPrimeDivisor (Q j)) (Z : Set X) (hZ : Z = nonSimpleNormalCrossingsLocus (Sum.elim (fun _ : Unit => P) Q) [])
    (hZc : IsClosed Z) (hPZ : ¬ (P.support : Set X) ⊆ Z) {W : Scheme.{u}} {π : W ⟶ X} (hA : IsAdmissibleEnd p Z W π) :
    (IsReducedPrimeDivisor (strictTransformReduced π Z P) ∧ ¬ ((strictTransformReduced π Z P).support : Set W) ⊆ π.base ⁻¹' Z) ∧
    (∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (strictTransformReduced π Z (Q j))) ∧
    (∀ j, ¬ ((Q j).support : Set X) ⊆ Z →
      IsReducedPrimeDivisor (strictTransformReduced π Z (Q j)) ∧ ¬ ((strictTransformReduced π Z (Q j)).support : Set W) ⊆ π.base ⁻¹' Z) ∧
    (∀ w, π.base w ∉ Z → IsSimpleNormalCrossingsBoundaryAt (Sum.elim (fun _ : Unit => strictTransformReduced π Z P) (fun j => strictTransformReduced π Z (Q j))) [] w) ∧
    (∀ j, ¬ ((strictTransformReduced π Z P).support : Set W) ⊆ (strictTransformReduced π Z (Q j)).support) := by
  have hB : ∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Sum.elim (fun _ : Unit => P) Q i) := by
    rintro (i | j)
    · exact hP.1
    · exact (hQ j).1
  obtain ⟨M', Ex', h⟩ := hA (Unit ⊕ κ) (Sum.elim (fun _ : Unit => P) Q) [] hB (by simp)
  obtain ⟨hP', hPn, G, -, -, hG⟩ := hPr k X p Z hZc _ _ _ _ h (Sum.inl ()) hP hPZ
  have hQ' : ∀ j, ¬ ((Q j).support : Set X) ⊆ Z → IsReducedPrimeDivisor (strictTransformReduced π Z (Q j)) ∧
      ¬ ((strictTransformReduced π Z (Q j)).support : Set W) ⊆ π.base ⁻¹' Z ∧ M' (Sum.inr j) ≤ strictTransformReduced π Z (Q j) := by
    intro j hj
    obtain ⟨h1, h2, G', -, -, hG'⟩ := hPr k X p Z hZc _ _ _ _ h (Sum.inr j) (hQ j) hj
    refine ⟨h1, h2, ?_⟩
    have h3 : M' (Sum.inr j) = strictTransformReduced π Z (Q j) * G' := hG'
    rw [h3]
    exact mul_le_right _ _
  have hc : ∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (strictTransformReduced π Z (Q j)) := by
    intro j
    by_cases hj : ((Q j).support : Set X) ⊆ Z
    · rw [strictTransformReduced_eq_top_of_support_subset π Z (Q j) hj]
      exact Desingularization.Blowup.isLocallyGeneratedByNonZeroDivisor_top W
    · exact (hQ' j hj).1.1
  have hle : ∀ j, M' (Sum.inr j) ≤ strictTransformReduced π Z (Q j) := by
    intro j
    by_cases hj : ((Q j).support : Set X) ⊆ Z
    · rw [strictTransformReduced_eq_top_of_support_subset π Z (Q j) hj]
      exact le_top
    · exact (hQ' j hj).2.2
  have hoff : ∀ w, π.base w ∉ Z →
      IsSimpleNormalCrossingsBoundaryAt (Sum.elim (fun _ : Unit => strictTransformReduced π Z P) (fun j => strictTransformReduced π Z (Q j))) [] w := by
    intro w hw
    have h1 : IsSimpleNormalCrossingsBoundaryAt M' Ex' w := by
      refine ((admissibleSequenceIsoOffCenter k X p Z _ _ _ _ h w hw).1).2 ?_
      rw [hZ] at hw
      exact not_not.1 hw
    refine sncBoundaryOfDivisorsOfMembers W (Unit ⊕ κ) (Unit ⊕ κ) M' Ex' _ Sum.inl Sum.inl_injective ?_ ?_ w h1
    · rintro (i | j)
      · exact hP'.1
      · exact hc j
    · rintro (i | j)
      · have h3 : M' (Sum.inl ()) = strictTransformReduced π Z P * G := hG
        change M' (Sum.inl i) ≤ strictTransformReduced π Z P
        rw [show i = () from rfl, h3]
        exact mul_le_right _ _
      · exact hle j
  refine ⟨⟨hP', hPn⟩, hc, fun j hj => ⟨(hQ' j hj).1, (hQ' j hj).2.1⟩, hoff, ?_⟩
  intro j hsub
  obtain ⟨w, hw, hwZ⟩ := Set.not_subset.1 hPn
  have h1 := (isSimpleNormalCrossingsBoundaryAt_nil_iff _ _).1 (hoff w hwZ)
  refine false_of_isSncIdealFamily_of_le_of_ne _ h1 (Sum.inr j) (Sum.inl ()) (by simp) ?_ ?_
  · exact PrincipalizationInvariant.stalkIdeal_mono (le_of_support_subset_of_eq_vanishingIdeal (strictTransformReduced_eq_vanishingIdeal_support π Z P) hsub) w
  · exact (PrincipalizationInvariant.mem_support_iff_stalkIdeal_ne_top _ w).1 hw

end SncBoundaryOfRegularSubscheme

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
