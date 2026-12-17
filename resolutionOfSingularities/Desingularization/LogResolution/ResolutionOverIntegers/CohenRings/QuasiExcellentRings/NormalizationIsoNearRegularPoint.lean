import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteLocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.IdealSectionsFromBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ConductorBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ConductorBlowupOfNormalization

open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IdealSectionsFromBase

variable {Y N : Scheme.{u}} (q : N ⟶ Y)

theorem mem_basicOpen_iff_not_mem_primeIdealOf (U : Y.affineOpens) (y : Y) (hy : y ∈ U.1) (t : Γ(Y, U.1)) :
    y ∈ Y.basicOpen t ↔ t ∉ (U.2.primeIdealOf ⟨y, hy⟩).asIdeal := by
  have e := U.2.fromSpec_primeIdealOf ⟨y, hy⟩
  constructor
  · intro h
    have h0 : U.2.fromSpec (U.2.primeIdealOf ⟨y, hy⟩) ∈ Y.basicOpen t := by
      rw [e]
      exact h
    have h' : U.2.primeIdealOf ⟨y, hy⟩ ∈ U.2.fromSpec ⁻¹ᵁ Y.basicOpen t := h0
    rw [U.2.fromSpec_preimage_basicOpen] at h'
    exact h'
  · intro h
    have h' : U.2.primeIdealOf ⟨y, hy⟩ ∈ U.2.fromSpec ⁻¹ᵁ Y.basicOpen t := by
      rw [U.2.fromSpec_preimage_basicOpen]
      exact h
    have h'' : U.2.fromSpec (U.2.primeIdealOf ⟨y, hy⟩) ∈ Y.basicOpen t := h'
    rwa [e] at h''

theorem app_basicOpen_surjective_of_mul_mem_range [IsAffineHom q] (U : Y.affineOpens) (f : Γ(Y, U.1))
    (H : ∀ b : Γ(N, q ⁻¹ᵁ U.1), ∃ c, (q.app U.1).hom f * b = (q.app U.1).hom c) :
    Function.Surjective (q.app (Y.basicOpen f)).hom := by
  have iU : Y.basicOpen f ≤ U.1 := Y.basicOpen_le f
  have jU : q ⁻¹ᵁ Y.basicOpen f ≤ q ⁻¹ᵁ U.1 := fun _ h => iU h
  let rNU := (N.presheaf.map (homOfLE jU).op).hom
  let rSU := (Y.presheaf.map (homOfLE iU).op).hom
  let _ := rNU.toAlgebra
  have hlocN : IsLocalization.Away ((q.app U.1).hom f) Γ(N, q ⁻¹ᵁ Y.basicOpen f) :=
    (U.2.preimage q).isLocalization_of_eq_basicOpen ((q.app U.1).hom f) (homOfLE jU)
      (Scheme.preimage_basicOpen q f)
  let _ := rSU.toAlgebra
  have hlocS : IsLocalization.Away f Γ(Y, Y.basicOpen f) :=
    U.2.isLocalization_of_eq_basicOpen f (homOfLE iU) rfl
  have hu : IsUnit (rSU f) := IsLocalization.Away.algebraMap_isUnit f
  intro z
  obtain ⟨⟨b, ⟨_, m, rfl⟩⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (Submonoid.powers ((q.app U.1).hom f)) z
  dsimp only
  obtain ⟨c, hc⟩ := H b
  let w := (q.app (Y.basicOpen f)).hom (hu.unit⁻¹ : (Γ(Y, Y.basicOpen f))ˣ)
  have hw : rNU ((q.app U.1).hom f) * w = 1 := by
    rw [map_app_apply_eq_app_map_apply q iU f, ← map_mul, hu.mul_val_inv, map_one]
  have hb : rNU b = rNU ((q.app U.1).hom c) * w := by
    rw [← hc, map_mul, mul_comm (rNU _) (rNU b), mul_assoc, hw, mul_one]
  have hpow : w ^ (m + 1) * rNU ((q.app U.1).hom f) ^ m = w := by
    rw [pow_succ, mul_right_comm, ← mul_pow, mul_comm w, hw, one_pow, one_mul]
  refine ⟨rSU c * (hu.unit⁻¹ : (Γ(Y, Y.basicOpen f))ˣ) ^ (m + 1), ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq]
  show (q.app (Y.basicOpen f)).hom (rSU c * _) * rNU ((q.app U.1).hom f ^ m) = rNU b
  rw [map_mul, map_pow, ← map_app_apply_eq_app_map_apply q iU c, map_pow, hb, mul_assoc]
  exact congrArg (rNU ((q.app U.1).hom c) * ·) hpow

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ConductorBlowupOfNormalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ConductorBlowupOfNormalization

theorem normalizationIsoNearRegularPoint_of_stalkSurjective (hF : SigmaDescIsFinite.{u}) (hS : NormalizationStalkSurjectiveAtNormal.{u}) : NormalizationIsoNearRegularPoint.{u} := by
  intro Y _ hred ι _ X ν hfin hnorm y hreg
  have : IsReduced Y := hred
  have : IsFinite (Sigma.desc ν) := hF ι Y X ν hfin
  obtain ⟨V, hVd, -, hVi⟩ := hnorm.2
  obtain ⟨hdom, hic⟩ := Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain (Y.presheaf.stalk y)
  obtain ⟨U, hyU⟩ := Scheme.exists_affineOpens_mem y
  let φ := ((Sigma.desc ν).app U.1).hom
  let _ := φ.toAlgebra
  have : Module.Finite Γ(Y, U.1) Γ(∐ X, Sigma.desc ν ⁻¹ᵁ U.1) := (Sigma.desc ν).finite_app U.1 U.2
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := Γ(Y, U.1)) (M := Γ(∐ X, Sigma.desc ν ⁻¹ᵁ U.1))
  choose t ht a ha using fun k => hS Y hred ι X ν hfin hnorm U y hyU hdom hic (s k)
  let f := ∏ k, t k
  have hfP : f ∉ (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    intro h
    obtain ⟨k, -, hk⟩ := (Ideal.IsPrime.prod_mem_iff (p := (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal)).1 h
    exact ht k hk
  have hH : ∀ b : Γ(∐ X, Sigma.desc ν ⁻¹ᵁ U.1), ∃ c, φ f * b = φ c := by
    intro b
    have hb : b ∈ Submodule.span Γ(Y, U.1) (Set.range s) := hs ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨k, rfl⟩
      refine ⟨(∏ j ∈ Finset.univ.erase k, t j) * a k, ?_⟩
      rw [map_mul, ← ha k, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
    · exact ⟨0, by simp⟩
    · rintro x z _ _ ⟨c1, h1⟩ ⟨c2, h2⟩
      exact ⟨c1 + c2, by rw [mul_add, h1, h2, map_add]⟩
    · rintro r x _ ⟨c, h⟩
      refine ⟨r * c, ?_⟩
      show φ f * (φ r * x) = φ (r * c)
      rw [map_mul, ← h]
      ring
  have hD : IsAffineOpen (Y.basicOpen f) := U.2.basicOpen f
  have hsurj := app_basicOpen_surjective_of_mul_mem_range (Sigma.desc ν) U f hH
  have hinj := app_injective_of_isReduced (Sigma.desc ν) V hVd hVi (Y.basicOpen f)
  have hiso : IsIso ((Sigma.desc ν).app (Y.basicOpen f)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj, hsurj⟩
  exact ⟨Y.basicOpen f, (mem_basicOpen_iff_not_mem_primeIdealOf U y hyU f).2 hfP,
    (isIso_morphismRestrict_iff_isIso_app (f := Sigma.desc ν) hD).2 hiso⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
