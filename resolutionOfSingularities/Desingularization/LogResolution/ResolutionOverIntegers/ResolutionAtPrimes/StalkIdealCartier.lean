import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionAtPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.LocalizationAwayIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.IdealSheafOrder
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.StrictNormalCrossingsCartier

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup

variable {Y : Scheme.{u}}

theorem mem_basicOpen_of_mem_primeCompl (U : Y.affineOpens) (y : Y) (hy : y ∈ U.1) (t : Γ(Y, U.1))
    (ht : t ∈ (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl) : y ∈ Y.basicOpen t := by
  let := Y.presheaf.algebra_section_stalk ⟨y, hy⟩
  have := U.2.isLocalization_stalk ⟨y, hy⟩
  rw [Y.mem_basicOpen t y hy]
  exact IsLocalization.map_units (Y.presheaf.stalk y)
    (⟨t, ht⟩ : (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl)

theorem exists_mul_mem_of_map_germ_eq [IsLocallyNoetherian Y] (U : Y.affineOpens) (y : Y) (hy : y ∈ U.1)
    (I K : Ideal Γ(Y, U.1))
    (h : I.map (Y.presheaf.germ U.1 y hy).hom = K.map (Y.presheaf.germ U.1 y hy).hom) :
    ∃ t ∈ (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl,
      (∀ a ∈ I, t * a ∈ K) ∧ ∀ a ∈ K, t * a ∈ I := by
  have : IsNoetherianRing Γ(Y, U.1) := IsLocallyNoetherian.component_noetherian U
  let := Y.presheaf.algebra_section_stalk ⟨y, hy⟩
  have := U.2.isLocalization_stalk ⟨y, hy⟩
  obtain ⟨t₁, ht₁, h₁⟩ := exists_mul_mem_of_map_le (B := Y.presheaf.stalk y)
    (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl I K
    (IsNoetherian.noetherian I) h.le
  obtain ⟨t₂, ht₂, h₂⟩ := exists_mul_mem_of_map_le (B := Y.presheaf.stalk y)
    (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl K I
    (IsNoetherian.noetherian K) h.ge
  refine ⟨t₁ * t₂, mul_mem ht₁ ht₂, fun a ha => ?_, fun a ha => ?_⟩
  · rw [mul_comm t₁ t₂, mul_assoc]; exact K.mul_mem_left _ (h₁ a ha)
  · rw [mul_assoc]; exact I.mul_mem_left _ (h₂ a ha)

theorem ideal_affineBasicOpen_eq_map (U : Y.affineOpens) (t : Γ(Y, U.1)) (I : Y.IdealSheafData)
    (K : Ideal Γ(Y, U.1)) (h₁ : ∀ a ∈ I.ideal U, t * a ∈ K) (h₂ : ∀ a ∈ K, t * a ∈ I.ideal U) :
    I.ideal (Y.affineBasicOpen t) = K.map (Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op).hom := by
  let : Algebra Γ(Y, U.1) Γ(Y, Y.basicOpen t) :=
    (Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op).hom.toAlgebra
  have : IsLocalization.Away t Γ(Y, Y.basicOpen t) := U.2.isLocalization_of_eq_basicOpen t _ rfl
  rw [← I.map_ideal_basicOpen U t]
  exact le_antisymm (map_le_map_of_mul_mem t _ _ h₁) (map_le_map_of_mul_mem t _ _ h₂)

theorem isStrictNormalCrossingsDivisorAt_of_stalkIdeal_eq_span_prod [IsLocallyNoetherian Y] (D : Y.IdealSheafData) (y : Y)
    (hreg : IsRegularLocalRing (Y.presheaf.stalk y)) (n : ℕ) (x : Fin n → Y.presheaf.stalk y)
    (J : Finset (Fin n)) (hx : IsRegularParameterSystem (Y.presheaf.stalk y) n x)
    (hD : stalkIdeal D y = Ideal.span {∏ i ∈ J, x i}) : IsStrictNormalCrossingsDivisorAt D y := by
  obtain ⟨U, hyU⟩ := Y.exists_affineOpens_mem y
  let := Y.presheaf.algebra_section_stalk ⟨y, hyU⟩
  have := U.2.isLocalization_stalk ⟨y, hyU⟩
  choose a u hau using fun i =>
    exists_eq_unit_mul_algebraMap (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl (x i)
  have hxe : x = fun i => (u i : Y.presheaf.stalk y) * Y.presheaf.germ U.1 y hyU (a i) :=
    funext hau
  have hunit : IsUnit (∏ i ∈ J, (u i : Y.presheaf.stalk y)) := by
    rw [← Units.coe_prod]; exact Units.isUnit _
  have hprod : Ideal.span {∏ i ∈ J, x i} =
      Ideal.span {Y.presheaf.germ U.1 y hyU (∏ i ∈ J, a i)} := by
    rw [hxe, Finset.prod_mul_distrib, map_prod]
    exact Ideal.span_singleton_mul_left_unit hunit _
  have hmap : (D.ideal U).map (Y.presheaf.germ U.1 y hyU).hom =
      (Ideal.span {∏ i ∈ J, a i}).map (Y.presheaf.germ U.1 y hyU).hom := by
    rw [← stalkIdeal_eq_map_germ D y U hyU, hD, hprod, Ideal.map_span, Set.image_singleton]
    try rfl
  obtain ⟨t, ht, h₁, h₂⟩ := exists_mul_mem_of_map_germ_eq U y hyU _ _ hmap
  have hyt : y ∈ Y.basicOpen t := mem_basicOpen_of_mem_primeCompl U y hyU t ht
  refine ⟨hreg, Y.affineBasicOpen t, hyt, n,
    fun i => (Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op).hom (a i), J, ?_, ?_⟩
  · have hg : (fun i => Y.presheaf.germ (Y.affineBasicOpen t).1 y hyt
        ((Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op).hom (a i))) =
        fun i => Y.presheaf.germ U.1 y hyU (a i) := by
      funext i; exact Y.presheaf.germ_res_apply _ y hyt (a i)
    rw [hg]
    refine ⟨?_, hx.2⟩
    rw [← hx.1, hxe, span_range_unit_mul]
  · rw [ideal_affineBasicOpen_eq_map U t D _ h₁ h₂, Ideal.map_span, Set.image_singleton, map_prod]
    rfl

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.StrictNormalCrossingsCartier
