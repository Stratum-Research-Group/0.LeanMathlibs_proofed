import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceCartier
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceSmooth
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransformExistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceRebase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionByDimension.AdmissibleSequenceReindex
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionByDimension.AdmissibleSequenceBundle
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

open Classical

namespace SncBoundaryOfRegularSubscheme

def IsAdmissibleEnd {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (Z : Set X) (W : Scheme.{u}) (π : W ⟶ X) :
    Prop :=
  ∀ (ι : Type) (F : ι → X.IdealSheafData) (Ex : List X.IdealSheafData), (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (F i)) →
    (∀ D ∈ Ex, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D) →
    ∃ (M' : ι → W.IdealSheafData) (Ex' : List W.IdealSheafData), IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial F Ex) (⟨W, π, M', Ex'⟩ : BlowupSequenceState X ι)

theorem isReachableByAdmissibleBlowups_mono {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) {Z Z' : Set X} (h : Z ⊆ Z')
    {ι : Type} {s t : BlowupSequenceState X ι} (hst : IsReachableByAdmissibleBlowups p Z s t) : IsReachableByAdmissibleBlowups p Z' s t := by
  refine Relation.ReflTransGen.mono ?_ _ _ hst
  rintro a b ⟨C, f, h1, h2, h3, h4⟩
  exact ⟨C, f, h1, h2, fun x hx => h (h3 hx), h4⟩

theorem isAdmissibleEnd_mono {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) {Z Z' : Set X} (h : Z ⊆ Z')
    {W : Scheme.{u}} {π : W ⟶ X} (hA : IsAdmissibleEnd p Z W π) : IsAdmissibleEnd p Z' W π := by
  intro ι F Ex hF hEx
  obtain ⟨M', Ex', h'⟩ := hA ι F Ex hF hEx
  exact ⟨M', Ex', isReachableByAdmissibleBlowups_mono p h h'⟩

theorem isAdmissibleEnd_of_isReachableByAdmissibleBlowups {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (Z : Set X) {κ : Type} (M : κ → X.IdealSheafData) (t : BlowupSequenceState X κ)
    (ht : IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M []) t) : IsAdmissibleEnd p Z t.W t.π := by
  intro ι F Ex hF hEx
  have hN : ∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Sum.elim F (fun e : Fin Ex.length => Ex.get e) j) := by
    rintro (i | e)
    · exact hF i
    · exact hEx _ (List.get_mem _ _)
  obtain ⟨N', h1⟩ := admissibleSequenceCarriesDivisors_of_smooth admissibleSequenceSmooth existsPrincipalTransform k X p Z κ (ι ⊕ Fin Ex.length) M [] t ht _ hN
  have h2 := admissibleSequenceReindex k X p Z _ _ (Sum.inr : ι ⊕ Fin Ex.length → κ ⊕ (ι ⊕ Fin Ex.length)) _ _ _ h1
  have h3 := admissibleSequenceBundleExceptional k X p Z ι F Ex ⟨t.W, t.π, N', t.Ex⟩ h2
  exact ⟨_, _, h3⟩

theorem smooth_comp_of_isAdmissibleEnd {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] {Z : Set X} {W : Scheme.{u}} {π : W ⟶ X} (hA : IsAdmissibleEnd p Z W π) :
    Smooth (π ≫ p) ∧ LocallyOfFiniteType (π ≫ p) ∧ QuasiCompact (π ≫ p) := by
  obtain ⟨M', Ex', h⟩ := hA PEmpty (fun e => e.elim) [] (fun e => e.elim) (by simp)
  obtain ⟨h1, h2, h3, -⟩ := admissibleSequenceSmooth k X p Z _ _ _ _ h
  exact ⟨h1, h2, h3⟩

theorem isAdmissibleEnd_comp {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] {Z : Set X} {W : Scheme.{u}} {π : W ⟶ X} (hA : IsAdmissibleEnd p Z W π) {Z' : Set W}
    (hZ : Z' ⊆ π.base ⁻¹' Z) {W' : Scheme.{u}} {π' : W' ⟶ W} (hA' : IsAdmissibleEnd (π ≫ p) Z' W' π') : IsAdmissibleEnd p Z W' (π' ≫ π) := by
  intro ι F Ex hF hEx
  obtain ⟨M₁, Ex₁, h1⟩ := hA ι F Ex hF hEx
  obtain ⟨c1, c2⟩ := admissibleSequenceIsEffectiveCartier_of_smooth admissibleSequenceSmooth k X p Z ι F Ex _ h1 hF hEx
  obtain ⟨M₂, Ex₂, h2⟩ := hA' ι M₁ Ex₁ c1 c2
  exact ⟨M₂, Ex₂, h1.trans (admissibleSequenceRebase k X W p π Z Z' ι M₁ Ex₁ _ hZ h2)⟩

theorem support_strictTransformReduced {W X : Scheme.{u}} (π : W ⟶ X) (Z : Set X) (P : X.IdealSheafData) :
    ((strictTransformReduced π Z P).support : Set W) = closure (π.base ⁻¹' ((P.support : Set X) \ Z)) := by
  rw [strictTransformReduced, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

theorem strictTransformReduced_eq_top_of_support_subset {W X : Scheme.{u}} (π : W ⟶ X) (Z : Set X) (P : X.IdealSheafData) (h : (P.support : Set X) ⊆ Z) :
    strictTransformReduced π Z P = ⊤ := by
  have h0 : (⟨closure (π.base ⁻¹' ((P.support : Set X) \ Z)), isClosed_closure⟩ : TopologicalSpace.Closeds W) = ⊥ := by
    apply TopologicalSpace.Closeds.ext
    simp [Set.sdiff_eq_empty.2 h]
  rw [strictTransformReduced, h0, Scheme.IdealSheafData.vanishingIdeal_bot]

theorem strictTransformReduced_eq_vanishingIdeal_support {W X : Scheme.{u}} (π : W ⟶ X) (Z : Set X) (P : X.IdealSheafData) :
    strictTransformReduced π Z P = Scheme.IdealSheafData.vanishingIdeal (strictTransformReduced π Z P).support := by
  have : (strictTransformReduced π Z P).support = ⟨closure (π.base ⁻¹' ((P.support : Set X) \ Z)), isClosed_closure⟩ :=
    TopologicalSpace.Closeds.ext (support_strictTransformReduced π Z P)
  rw [this]
  rfl

theorem strictTransformReduced_id {X : Scheme.{u}} (Z : Set X) (hZ : IsClosed Z) (P : X.IdealSheafData) (hP : IsReducedPrimeDivisor P)
    (hPZ : ¬ (P.support : Set X) ⊆ Z) : strictTransformReduced (𝟙 X) Z P = P := by
  obtain ⟨-, hv, hirr⟩ := hP
  have hcl : closure ((P.support : Set X) \ Z) = (P.support : Set X) := by
    apply subset_antisymm
    · exact closure_minimal Set.sdiff_subset P.support.isClosed
    · obtain ⟨x, hx, hxZ⟩ := Set.not_subset.1 hPZ
      intro y hy
      rw [mem_closure_iff]
      intro o ho hyo
      obtain ⟨z, hz1, hz2, hz3⟩ := hirr.isPreirreducible o Zᶜ ho hZ.isOpen_compl ⟨y, hy, hyo⟩ ⟨x, hx, hxZ⟩
      exact ⟨z, hz2, hz1, hz3⟩
  have h0 : (⟨closure ((𝟙 X : X ⟶ X).base ⁻¹' ((P.support : Set X) \ Z)), isClosed_closure⟩ : TopologicalSpace.Closeds X)
      = P.support := by
    apply TopologicalSpace.Closeds.ext
    simpa using hcl
  rw [strictTransformReduced, h0, ← hv]

theorem le_of_support_subset_of_eq_vanishingIdeal {X : Scheme.{u}} {P Q : X.IdealSheafData} (hP : P = Scheme.IdealSheafData.vanishingIdeal P.support)
    (h : (P.support : Set X) ⊆ Q.support) : Q ≤ P := by
  rw [hP, ← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
  exact h

end SncBoundaryOfRegularSubscheme

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
