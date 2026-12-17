import Desingularization.FunctorialResolution.Ingredients.NormalizedTowerCenters
import Desingularization.FunctorialResolution.NormalizationExistence.ExistenceAndUniqueness
import Desingularization.FunctorialResolution.TowerExtension.ClosedPointFibres
import Desingularization.FunctorialResolution.TowerAppend.DenseExtensionality
import Desingularization.FunctorialResolution.BlowupTowerPositivity.BlowupTowerPositivity
import Desingularization.FunctorialResolution.ReducedBlowup
import Desingularization.FunctorialResolution.InitialTowerRule.TrivialTower
import Desingularization.FunctorialResolution.AffineCharts.FractionRingToBlowup
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Functorial Desingularization.SingleBlowup.BlowupResolutions

universe u

namespace Desingularization.FunctorialResolution.NormalizedBlowupCharts

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.Ingredients

private theorem bijective_iff_isIntegrallyClosed' (A : Type*) [CommRing A] :
    Function.Bijective (algebraMap A (integralClosure A (FractionRing A))) ↔ IsIntegrallyClosed A := by
  rw [isIntegrallyClosed_iff (FractionRing A)]
  constructor
  · intro h x hx
    obtain ⟨y, hy⟩ := h.2 ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · intro h
    refine ⟨fun a b hab => IsFractionRing.injective A (FractionRing A) (congrArg Subtype.val hab), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := h hx
    exact ⟨y, Subtype.ext hy⟩

theorem algebraMap_integralClosure_bijective_of_normal {Z : Scheme.{u}} [IsAffine Z] [IsLocallyNoetherian Z] [IsReduced Z] (hZ : IsNormalScheme Z) :
    Function.Bijective (algebraMap Γ(Z, ⊤) (integralClosure Γ(Z, ⊤) (FractionRing Γ(Z, ⊤)))) := by
  have hloc := Desingularization.FunctorialResolution.IntegralClosurePowers.isNormal_localization_maximal_sections
    hZ (isAffineOpen_top Z)
  have key : IsIntegrallyClosed Γ(Z, ⊤) := by
    rw [isIntegrallyClosed_iff (FractionRing Γ(Z, ⊤))]
    intro x hx
    obtain ⟨⟨c, ⟨α, hα⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors Γ(Z, ⊤)) x
    dsimp only at hx ⊢
    obtain ⟨p, hpm, hp⟩ := hx
    have hq : Polynomial.aeval (algebraMap Γ(Z, ⊤) (FractionRing Γ(Z, ⊤)) c) (p.scaleRoots α) = 0 := by
      have h0 := Polynomial.scaleRoots_aeval_eq_zero (r := α) hp
      rwa [show algebraMap Γ(Z, ⊤) (FractionRing Γ(Z, ⊤)) α * IsLocalization.mk' (FractionRing Γ(Z, ⊤)) c ⟨α, hα⟩ =
        algebraMap Γ(Z, ⊤) (FractionRing Γ(Z, ⊤)) c from IsLocalization.mk'_spec' _ c ⟨α, hα⟩] at h0
    rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
      ← map_zero (algebraMap Γ(Z, ⊤) (FractionRing Γ(Z, ⊤)))] at hq
    have hq' := IsFractionRing.injective Γ(Z, ⊤) (FractionRing Γ(Z, ⊤)) hq
    rw [Polynomial.eval_eq_sum_range, Polynomial.natDegree_scaleRoots, Finset.sum_range_succ,
      Polynomial.coeff_scaleRoots, hpm.coeff_natDegree, Nat.sub_self, pow_zero, one_mul, one_mul] at hq'
    have heq : c ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree,
        (fun j => p.coeff (p.natDegree - j)) (p.natDegree - i) * α ^ (1 * (p.natDegree - i)) * c ^ i = 0 := by
      rw [← hq', add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      simp only [one_mul, Nat.sub_sub_self hi.le, Polynomial.coeff_scaleRoots]
    obtain ⟨y, hy⟩ := Desingularization.FunctorialResolution.IntegralClosurePowers.pow_dvd_of_integral_equation_of_locally_normal
      hloc α hα c 1 p.natDegree (fun j => p.coeff (p.natDegree - j)) heq
    refine ⟨y, (IsLocalization.eq_mk'_iff_mul_eq).2 ?_⟩
    rw [← map_mul, ← hy, pow_one]
    exact congrArg _ (mul_comm _ _)
  exact (bijective_iff_isIntegrallyClosed' Γ(Z, ⊤)).2 key

theorem algebraMap_integralClosure_bijective_of_ringEquiv {A A' : Type u} [CommRing A] [CommRing A'] (e : A ≃+* A')
    (h : Function.Bijective (algebraMap A (integralClosure A (FractionRing A)))) :
    Function.Bijective (algebraMap A' (integralClosure A' (FractionRing A'))) := by
  have := (bijective_iff_isIntegrallyClosed' A).1 h
  exact (bijective_iff_isIntegrallyClosed' A').2 (IsIntegrallyClosed.of_equiv e)

theorem isIso_restrict_of_normal_stalks {Y N : Scheme.{u}} [IsLocallyNoetherian Y] [IsReduced Y] (ν : N ⟶ Y) (hν : IsNormalization ν)
    (O : Y.Opens)
    (hO : ∀ y ∈ O, IsDomain (Y.presheaf.stalk y) ∧ IsIntegrallyClosed (Y.presheaf.stalk y)) :
    IsIso (ν ∣_ O) := by
  obtain ⟨hfin, hN, U, hUd, hUiso, hUpre⟩ := hν
  apply Desingularization.FunctorialResolution.NormalizationExistence.isIso_restrict_of_affineOpens
  intro W hW
  obtain ⟨eN⟩ := Desingularization.FunctorialResolution.NormalizationExistence.normalization_sections_of_isFinite
    ν hN U hUd hUpre W
  have hWn : IsNormalScheme (W.1 : Scheme.{u}) :=
    Desingularization.FunctorialResolution.NormalizationExistence.isNormalScheme_opens W.1
      fun x hx => hO x (hW hx)
  have : IsAffine (W.1 : Scheme.{u}) := W.2
  have h2 := algebraMap_integralClosure_bijective_of_ringEquiv W.1.topIso.commRingCatIsoToRingEquiv
    (algebraMap_integralClosure_bijective_of_normal hWn)
  have hbij : Function.Bijective (ν.app W.1).hom := by
    let := (ν.app W.1).hom.toAlgebra
    have hcomp : ⇑(ν.app W.1).hom =
        eN.symm ∘ algebraMap Γ(Y, W.1) (integralClosure Γ(Y, W.1) (FractionRing Γ(Y, W.1))) := by
      funext r
      exact (eN.symm.commutes r).symm
    rw [hcomp]
    exact eN.symm.bijective.comp h2
  have : IsAffine (ν ⁻¹ᵁ W.1 : Scheme.{u}) := W.2.preimage ν
  have hiso : IsIso (ν ∣_ W.1).appTop := by
    rw [morphismRestrict_appTop]
    have : IsIso (ν.app (W.1.ι ''ᵁ ⊤)) := by
      rw [Scheme.Opens.ι_image_top]
      exact (ConcreteCategory.isIso_iff_bijective _).2 hbij
    exact IsIso.comp_isIso' this (Functor.map_isIso _ _)
  exact Desingularization.FunctorialResolution.IntegralClosurePowers.isIso_of_affine_of_isIso_globalSectionsMap _

end Desingularization.FunctorialResolution.NormalizedBlowupCharts
