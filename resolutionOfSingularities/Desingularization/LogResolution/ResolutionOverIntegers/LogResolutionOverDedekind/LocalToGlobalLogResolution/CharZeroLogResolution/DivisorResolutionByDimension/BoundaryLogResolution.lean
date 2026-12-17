import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.SmoothOfRegular
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.OpenSncPairLocus
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceSmooth
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.IrreducibleComponentList
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.IrreducibleComponentCartier
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.SncComponentList
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceOffCenter
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.BoundarySupportTransform
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.SncBoundaryPair
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceRebase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceBlowup
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace BoundarySupportVanishingIdeal

theorem isNoetherian_of_locallyOfFiniteType_of_quasiCompact {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    [QuasiCompact p] : IsNoetherian X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  constructor

theorem isInvertibleAt_of_not_mem_support {X : Scheme.{u}} (a : X.IdealSheafData) (x : X) (hx : x ∉ a.support) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsInvertibleAt a x := by
  have h : stalkIdeal a x = ⊤ := by
    by_contra hne
    exact hx ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.memSupportIffStalkIdealNeTop X a x).2 hne)
  refine ⟨1, one_mem _, ?_⟩
  rw [h, Ideal.span_singleton_one]

theorem boundarySupport_vanishingIdeal {X : Scheme.{u}} {q : ℕ} (V : Fin q → TopologicalSpace.Closeds X) :
    boundarySupport (fun j => Scheme.IdealSheafData.vanishingIdeal (V j)) [] = ⋃ j, (V j : Set X) := by
  ext x
  unfold boundarySupport
  simp [Scheme.IdealSheafData.coe_support_vanishingIdeal]

end BoundarySupportVanishingIdeal

theorem logResolutionOfBoundaryCharZero_of_divisorialPreimage (hB : EmbeddedResolutionOfDivisorsCharZero.{u}) (hDP : DivisorialPreimage.{u}) : LogResolutionOfBoundaryCharZero.{u} := by
  intro k _ _ X f _ _ _ hreg Bd Z hBd hZ hZB hint hoff
  have hsm : Smooth f := smoothOfRegularOfCharZero k X f hreg
  have hXn : IsNoetherian X := BoundarySupportVanishingIdeal.isNoetherian_of_locallyOfFiniteType_of_quasiCompact f
  set N : Set X := {x | ¬ IsSimpleNormalCrossingsAt X Bd x} with hN
  have hNcl : IsClosed N := by
    have h := isOpenSncPairLocus k X f Bd hBd
    refine ⟨?_⟩
    have e : Nᶜ = {x | IsSimpleNormalCrossingsAt X Bd x} := by
      ext x
      simp [hN]
    rw [e]
    exact h
  have hNZ : N ⊆ Z := fun x hx => by
    by_contra hxZ
    exact hx (hoff x hxZ)
  have hNB : N ⊆ Bd := hNZ.trans hZB
  obtain ⟨t₁, h₁, D, hD, hDs⟩ := hDP k X f Bd N hBd hint hNcl hNB (fun x hx => not_not.1 hx)
  obtain ⟨hs₁, hl₁, hq₁, -⟩ := admissibleSequenceSmooth k X f N PEmpty _ _ t₁ h₁
  have hWn : IsNoetherian t₁.W := BoundarySupportVanishingIdeal.isNoetherian_of_locallyOfFiniteType_of_quasiCompact (t₁.π ≫ f)
  obtain ⟨q, V, hV⟩ := existsIrreducibleComponentList t₁.W (D.support : Set t₁.W) D.support.isClosed
  have hcart := isEffectiveCartierOfIrreducibleComponent k t₁.W (t₁.π ≫ f) D hD q V hV
  have hV' : IsIrreducibleComponentList (t₁.π.base ⁻¹' Bd) V := hDs ▸ hV
  have hsupp : boundarySupport (fun j => Scheme.IdealSheafData.vanishingIdeal (V j)) [] = t₁.π.base ⁻¹' Bd := by
    rw [BoundarySupportVanishingIdeal.boundarySupport_vanishingIdeal, hV'.2.1]
  have hbad : nonSimpleNormalCrossingsLocus (fun j => Scheme.IdealSheafData.vanishingIdeal (V j)) [] ⊆ t₁.π.base ⁻¹' N := by
    intro w hw
    by_contra hwN
    have h2 : IsSimpleNormalCrossingsAt X Bd (t₁.π.base w) := not_not.1 hwN
    have h3 := ((admissibleSequenceIsoOffCenter k X f N PEmpty _ _ t₁ h₁ w hwN).2 Bd).2 h2
    exact hw (sncComponentsOfSimpleNormalCrossingsAt t₁.W (t₁.π.base ⁻¹' Bd) q V hV' w h3)
  obtain ⟨t₂, h₂, hsnc⟩ := hB k t₁.W (t₁.π ≫ f) (Fin q) _ hcart
  have hsupp₂ := supportTransform_eq_preimage k t₁.W (t₁.π ≫ f) _ (Fin q) _ _ t₂ h₂
    (hbad.trans (by rw [hsupp]; exact Set.preimage_mono hNB))
  have h₃ := admissibleSequenceRebase k X t₁.W f t₁.π N _ (Fin q) _ _ t₂ hbad h₂
  obtain ⟨a, ha, haN⟩ := ReachableSingleBlowup.exists_isBlowupAlongIdealSheaf_of_isReachable f N
    (⟨t₁.W, t₁.π, _, []⟩ : BlowupSequenceState X (Fin q)) (⟨t₂.W, t₂.π ≫ t₁.π, t₂.M, t₂.Ex⟩ : BlowupSequenceState X (Fin q))
    (admissibleSequenceIsBlowup k X f N PEmpty _ _ t₁ h₁) h₃
  refine ⟨a, t₂.W, t₂.π ≫ t₁.π, ha, haN.trans hNZ, ?_, ?_⟩
  · intro x hx
    exact BoundarySupportVanishingIdeal.isInvertibleAt_of_not_mem_support a x (fun hxa => haN hxa hx)
  · intro w
    have h4 := isSimpleNormalCrossingsAtOfSncBoundary t₂.W (Fin q) t₂.M t₂.Ex w (hsnc w)
    rw [hsupp₂, hsupp] at h4
    exact h4

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
