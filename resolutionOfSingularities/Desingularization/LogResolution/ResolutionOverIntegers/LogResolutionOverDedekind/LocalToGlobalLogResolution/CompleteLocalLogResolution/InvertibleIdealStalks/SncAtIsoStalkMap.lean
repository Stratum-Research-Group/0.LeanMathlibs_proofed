import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SchemeLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.OrderPullback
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

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

namespace InvertibleIdealPullback

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

theorem stalkIdeal_eq_hironakaStalkIdeal {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    stalkIdeal I x = Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal I x := by
  unfold stalkIdeal Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal
  exact iSup_subtype'

theorem stalkIdeal_comap {X Y : Scheme.{u}} (h : Y ⟶ X) (I : X.IdealSheafData) (y : Y) :
    stalkIdeal (I.comap h) y = Ideal.map (h.stalkMap y).hom (stalkIdeal I (h.base y)) := by
  rw [stalkIdeal_eq_hironakaStalkIdeal, stalkIdeal_eq_hironakaStalkIdeal, Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_comap]

theorem stalkIdeal_eq_map_germ {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) (U : X.affineOpens)
    (hx : x ∈ U.1) : stalkIdeal I x = Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U) := by
  rw [stalkIdeal_eq_hironakaStalkIdeal, Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_eq_map_germ]

theorem map_mem_nonZeroDivisors {O O' : Type u} [CommRing O] [CommRing O'] (e : O ≃+* O') {f : O}
    (hf : f ∈ nonZeroDivisors O) : e f ∈ nonZeroDivisors O' := by
  rw [mem_nonZeroDivisors_iff_right] at hf ⊢
  intro y hy
  have h1 : e.symm y * f = 0 := by
    apply e.injective
    rw [map_mul, RingEquiv.apply_symm_apply, hy, map_zero]
  have h2 := hf _ h1
  simpa using congrArg e h2

theorem map_symm_map {O O' : Type u} [CommRing O] [CommRing O'] (e : O ≃+* O') (I : Ideal O) :
    (I.map e).map e.symm = I :=
  Ideal.map_of_equiv e

theorem isInvertibleIdeal_map {O O' : Type u} [CommRing O] [CommRing O'] (e : O ≃+* O') (I : Ideal O)
    (h : IsInvertibleIdeal O I) : IsInvertibleIdeal O' (I.map e) := by
  obtain ⟨f, hf, rfl⟩ := h
  exact ⟨e f, map_mem_nonZeroDivisors e hf, by rw [Ideal.map_span, Set.image_singleton]⟩

theorem isInvertibleIdeal_map_iff {O O' : Type u} [CommRing O] [CommRing O'] (e : O ≃+* O') (I : Ideal O) :
    IsInvertibleIdeal O' (I.map e) ↔ IsInvertibleIdeal O I := by
  refine ⟨fun h => ?_, isInvertibleIdeal_map e I⟩
  have := isInvertibleIdeal_map e.symm _ h
  rwa [map_symm_map] at this

theorem isSncIdealFamily_map {O O' : Type u} [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O']
    (e : O ≃+* O') (P : Ideal O) {ι : Type} (H : ι → Ideal O) (h : IsSncIdealFamily O P H) :
    IsSncIdealFamily O' (P.map e) (fun j => (H j).map e) := by
  obtain ⟨hreg, n, z, b, a, hz, hP, hH, h1, h2, h3⟩ := h
  have := hreg
  refine ⟨IsRegularLocalRing.of_ringEquiv e, n, fun k => e (z k), b, a, ⟨?_, ?_⟩, ?_, ?_, h1, h2, h3⟩
  · rw [show (Set.range fun k => e (z k)) = e '' Set.range z from Set.range_comp e z, ← Ideal.map_span, hz.1,
      map_ringEquiv_maximalIdeal]
  · rw [← ringKrullDim_eq_of_ringEquiv e]
    exact hz.2
  · rw [hP, Ideal.map_span, Set.image_singleton, map_prod]
    simp only [map_pow]
  · intro j
    show Ideal.map e (H j) = _
    rw [hH j, Ideal.map_span, Set.image_singleton, map_prod]
    simp only [map_pow]

theorem isSncIdealFamily_map_iff {O O' : Type u} [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O']
    (e : O ≃+* O') (P : Ideal O) {ι : Type} (H : ι → Ideal O) :
    IsSncIdealFamily O' (P.map e) (fun j => (H j).map e) ↔ IsSncIdealFamily O P H := by
  refine ⟨fun h => ?_, isSncIdealFamily_map e P H⟩
  have := isSncIdealFamily_map e.symm _ _ h
  simpa only [map_symm_map] using this

end InvertibleIdealPullback

theorem isSncAt_iff_of_isIso_stalkMap : IsSncAtIffOfIsIsoStalkMap.{u} := by
  intro W Y ρ w hiso
  let e := (asIso (ρ.stalkMap w)).commRingCatIsoToRingEquiv
  have he : ∀ I : Ideal (Y.presheaf.stalk (ρ.base w)), Ideal.map (ρ.stalkMap w).hom I = I.map e :=
    fun I => rfl
  refine ⟨fun E ι dd => ?_, fun a => ?_⟩
  · unfold IsSncAt comapFamily
    simp only [InvertibleIdealPullback.stalkIdeal_comap, he]
    exact InvertibleIdealPullback.isSncIdealFamily_map_iff e _ _
  · unfold IsInvertibleAt
    rw [InvertibleIdealPullback.stalkIdeal_comap, he]
    exact InvertibleIdealPullback.isInvertibleIdeal_map_iff e _

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
