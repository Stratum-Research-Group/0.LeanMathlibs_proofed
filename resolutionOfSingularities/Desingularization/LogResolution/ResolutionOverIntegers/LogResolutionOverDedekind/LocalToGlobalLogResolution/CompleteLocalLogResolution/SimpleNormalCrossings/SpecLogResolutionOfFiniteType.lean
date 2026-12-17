import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.FiniteTypeLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.OrderPullback
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

namespace SncStalkIsomorphism

open Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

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

theorem isSncIdealFamily_map_ringEquiv {O O' : Type u} [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O']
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

theorem coe_support_comap {X Y : Scheme.{u}} (J : Y.IdealSheafData) (g : X ⟶ Y) :
    ((J.comap g).support : Set X) = g.base ⁻¹' (J.support : Set Y) := by
  rw [Scheme.IdealSheafData.support_comap]; rfl

theorem isSncAt_comap_of_isIso_stalkMap {W Y : Scheme.{u}} (ρ : W ⟶ Y) (w : W) [IsIso (ρ.stalkMap w)] (E : Y.IdealSheafData) {ι : Type}
    (dd : ι → Y.IdealSheafData) (h : IsSncAt E dd (ρ.base w)) : IsSncAt (E.comap ρ) (comapFamily dd ρ) w := by
  unfold IsSncAt comapFamily
  have hc : ∀ I : Y.IdealSheafData, stalkIdeal (I.comap ρ) w =
      (stalkIdeal I (ρ.base w)).map (asIso (ρ.stalkMap w)).commRingCatIsoToRingEquiv := fun I => by
    rw [stalkIdeal_comap]; rfl
  simp only [hc]
  exact isSncIdealFamily_map_ringEquiv _ _ _ h

variable {B : Type u} [CommRing B]

theorem stalkIdeal_idealSheafSpanSingleton (r : B) (x : Spec (CommRingCat.of B)) :
    stalkIdeal (idealSheafSpanSingleton r) x = Ideal.span {((Spec (CommRingCat.of B)).presheaf.germ ⊤ x trivial
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv r))} := by
  rw [stalkIdeal_eq_map_germ (idealSheafSpanSingleton r) x ⟨⊤, isAffineOpen_top _⟩ trivial, idealSheafSpanSingleton, Desingularization.Blowup.specIdealSheaf_ideal_top, Ideal.map_map,
    Ideal.map_span, Set.image_singleton]
  rfl

theorem isSncAt_spec_of_isSncAwayFrom {π : B} {ι : Type} {ξ : ι → B} (hR : IsSncAwayFrom π ξ) (x : Spec (CommRingCat.of B)) (hx : x ∉ zeroLocus π) :
    IsSncAt (idealSheafSpanSingleton π) (fun j => idealSheafSpanSingleton (ξ j)) x := by
  unfold IsSncAt
  have _hxp : x.asIdeal.IsPrime := PrimeSpectrum.isPrime x
  let e := (Spec.stalkIso (CommRingCat.of B) x).commRingCatIsoToRingEquiv.symm
  have he : ∀ r : B, stalkIdeal (idealSheafSpanSingleton r) x =
      (Ideal.span {algebraMap B (Localization.AtPrime x.asIdeal) r}).map e := by
    intro r
    rw [stalkIdeal_idealSheafSpanSingleton, Ideal.map_span, Set.image_singleton]
    congr 2
    exact (congrArg (fun f => CommRingCat.Hom.hom f r) (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of B) (x := x))).symm
  have hu : Ideal.span {algebraMap B (Localization.AtPrime x.asIdeal) π} = ⊤ := by
    rw [Ideal.span_singleton_eq_top]
    exact IsLocalization.map_units _ (⟨π, hx⟩ : x.asIdeal.primeCompl)
  have h0 := isSncIdealFamily_map_ringEquiv e ⊤ _ (hR x.asIdeal hx)
  rw [Ideal.map_top] at h0
  rw [he π, hu, Ideal.map_top]
  simp only [he]
  exact h0

end SncStalkIsomorphism

open Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SncStalkIsomorphism

theorem specHasLogResolutionOfFiniteType_of_hasLogResolution (hF : HasLogResolutionOverFFiniteField.{u}) : SpecHasLogResolutionOfFiniteType.{u} := by
  intro p _ κ D _ _ _ _ _ hκ π ι _ ξ hR S' b J hb hJ
  have : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing κ D
  have : IsProper b := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb
  let c : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of κ) := Spec.map (CommRingCat.ofHom (algebraMap κ D))
  have : LocallyOfFiniteType c := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  have hE : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((idealSheafSpanSingleton π).comap b) :=
    isLocallyGeneratedByNonZeroDivisor_comap_idealSheafSpanSingleton b π hb.1 (by rw [coe_support_comap, hJ])
  have hpr : ∀ j y, (stalkIdeal (comapFamily (fun j => idealSheafSpanSingleton (ξ j)) b j) y).IsPrincipal := by
    intro j y
    show (stalkIdeal ((idealSheafSpanSingleton (ξ j)).comap b) y).IsPrincipal
    rw [stalkIdeal_comap, stalkIdeal_idealSheafSpanSingleton, Ideal.map_span, Set.image_singleton]
    exact ⟨_, rfl⟩
  have hgood : ∀ y, y ∉ ((idealSheafSpanSingleton π).comap b).support →
      IsSncAt ((idealSheafSpanSingleton π).comap b) (comapFamily (fun j => idealSheafSpanSingleton (ξ j)) b) y := by
    intro y hy
    have hy' : b.base y ∉ zeroLocus π := by
      rw [← SetLike.mem_coe, coe_support_comap, support_idealSheafSpanSingleton] at hy; exact hy
    have : IsIso (b.stalkMap y) :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ResolvesByBlowupOfLocalResolution.isIso_stalkMap_off_center hb y (by rw [← SetLike.mem_coe, hJ]; exact hy')
    exact isSncAt_comap_of_isIso_stalkMap b y _ _ (isSncAt_spec_of_isSncAwayFrom hR _ hy')
  exact hF κ p hκ S' (b ≫ c) ((idealSheafSpanSingleton π).comap b) hE ι (comapFamily (fun j => idealSheafSpanSingleton (ξ j)) b) hpr hgood

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
