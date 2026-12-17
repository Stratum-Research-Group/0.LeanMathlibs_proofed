import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteLocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ProjectiveNormalizationProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ProjectiveOverBaseProperties
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.NormalizedBlowupIso
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.NormalizationBlowupIntegralClosurePow
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.NormalizationOfNormalScheme
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.NormalizedBlowupIsoOverOpen
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.QuasiProjectiveModification
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjectiveSpaceBlowupProjOver
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ReesAlgebraGradedHom
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.DehomogenizationAwayCharts
import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.AffineBlowupToProjectiveSpace
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjIsProper
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.LogResolution.ResolutionOverIntegers.IntegerLocalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.IntegralClosurePowSupport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.NormalizedBlowupIsBlowup

open Desingularization.LogResolution.ExistenceOfResolution

theorem isEmpty_of_isLocallyGeneratedByNonZeroDivisor_bot {X : Scheme.{u}} (h : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (⊥ : X.IdealSheafData)) : IsEmpty X := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, f, hx, hf, hU⟩ := h x
  have h0 : f = 0 := by
    have : f ∈ Ideal.span ({f} : Set Γ(X, U.1)) := Ideal.subset_span rfl
    rw [← hU] at this
    simpa using this
  subst h0
  have : Nontrivial Γ(X, U.1) := RingHom.domain_nontrivial (X.presheaf.germ U.1 x hx).hom
  exact nonZeroDivisors.ne_zero hf rfl

theorem isEmpty_of_isBlowupAlongIdealSheaf_bot {X X' : Scheme.{u}} {b : X' ⟶ X} (hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf b ⊥) : IsEmpty X' := by
  have h := hb.1
  rw [Scheme.IdealSheafData.comap_bot] at h
  exact isEmpty_of_isLocallyGeneratedByNonZeroDivisor_bot h

theorem isBlowupAlongIdealSheaf_comp_of_bot {X W X' : Scheme.{u}} (b : X' ⟶ X) (c : W ⟶ X') (hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf b ⊥) :
    Desingularization.Blowup.IsBlowupAlongIdealSheaf (c ≫ b) ⊥ := by
  have hX' : IsEmpty X' := isEmpty_of_isBlowupAlongIdealSheaf_bot hb
  have hW : IsEmpty W := ⟨fun w => hX'.false (c.base w)⟩
  refine ⟨fun w => (hW.false w).elim, fun T g hg => ?_⟩
  obtain ⟨h, hh, -⟩ := hb.2 T g hg
  have hT : IsEmpty T := ⟨fun t => hX'.false (h.base t)⟩
  refine ⟨isInitialOfIsEmpty.to W, isInitialOfIsEmpty.hom_ext _ _, fun k _ => isInitialOfIsEmpty.hom_ext _ _⟩

theorem isNoetherian_of_isFiniteOverProjective {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} (hf : IsFiniteOverProjective f) : IsNoetherian X := by
  obtain ⟨Y, g, ν, hg, hν, -⟩ := hf
  have : IsNoetherian Y := isNoetherianOfProjective R Y g hg
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian ν
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace ν
  exact {}

theorem exists_isBlowupAlongIdealSheaf_of_isNormalizedBlowup_of_ne_bot {X W : Scheme.{u}} [IsNoetherian X] (J : X.IdealSheafData) (ν : W ⟶ X)
    (hXi : IsIntegral X) (hXn : IsNormalScheme X) (hJ : J ≠ ⊥) (hν : IsNormalizedBlowup ν J) :
    ∃ J' : X.IdealSheafData, (J'.support : Set X) = J.support ∧ Desingularization.Blowup.IsBlowupAlongIdealSheaf ν J' := by
  obtain ⟨hWi, hqc, hqs, U, hU, hiso⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.normalizedBlowupIntegralIsoOverOpen J ν hXi inferInstance hJ hν
  have := hqc
  have := hqs
  have hNBl : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.IntegralClosurePowerBlowup.IsNormalizedBlowup ν J := by
    obtain ⟨hWn, X', b, c, hb, hcb, hcf, V, hVd, hVpd, hVi⟩ := hν
    exact ⟨X', b, c, hb, hcb, hcf, hWn, V, hVd, hVi, hVpd⟩
  obtain ⟨d₀, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.toNormalizationIsBlowupOfIntegralClosurePow X W ν J (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.supportNowhereDenseOfNeBot J hXi hJ) hNBl
  obtain ⟨K, hKid, hKbl⟩ := hd (max d₀ 1) (le_max_left _ _)
  have : IsIso ν.fromNormalization := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.isIsoFromNormalizationOfNormal ν hXi hXn hWi ⟨U, hU, hiso⟩
  refine ⟨K.comap (inv ν.fromNormalization), ?_, ?_⟩
  · have hs := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.supportIntegralClosurePowEq (J.comap ν.fromNormalization) K (max d₀ 1) (by omega) hKid
    ext x
    simp only [Scheme.IdealSheafData.support_comap, hs, TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage]
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    simp
  · have := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.isBlowupCompIso ν.toNormalization ν.fromNormalization K hKbl
    rwa [Scheme.Hom.toNormalization_fromNormalization] at this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.NormalizedBlowupIsBlowup

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.NormalizedBlowupIsBlowup

theorem normalizedBlowupIsBlowup : NormalizedBlowupIsBlowup.{u} := by
  intro p _ A _ _ _ _ _ _ X f hXi hXn hfp W ρ J hρ
  have : IsNoetherian X := isNoetherian_of_isFiniteOverProjective hfp
  by_cases hJ : J = ⊥
  · subst hJ
    obtain ⟨-, X', b, c, hb, hcb, -, -⟩ := hρ
    exact ⟨⊥, rfl, hcb ▸ isBlowupAlongIdealSheaf_comp_of_bot b c hb⟩
  · obtain ⟨J', hs, hb⟩ := exists_isBlowupAlongIdealSheaf_of_isNormalizedBlowup_of_ne_bot J ρ hXi hXn hJ hρ
    exact ⟨J', TopologicalSpace.Closeds.ext hs, hb⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
