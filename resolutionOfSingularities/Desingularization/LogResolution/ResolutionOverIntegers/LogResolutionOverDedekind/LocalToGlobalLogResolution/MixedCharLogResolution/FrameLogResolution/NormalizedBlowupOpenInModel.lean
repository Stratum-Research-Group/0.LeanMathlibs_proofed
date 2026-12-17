import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.GoodChartSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationAtUnits
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupGluing

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h₁ : Dominates R₁ R₂) (h₂ : Dominates R₂ R₃) :
    Dominates R₁ R₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem inv_mem_of_isUnit {S : Subring K} {a : S} (h : IsUnit a) : (a : K)⁻¹ ∈ S := by
  obtain ⟨u, rfl⟩ := h
  have e : ((u : S) : K) * ((u⁻¹ : Sˣ) : S) = 1 := by exact_mod_cast congrArg Subtype.val u.mul_inv
  rw [inv_eq_of_mul_eq_one_right e]
  exact ((u⁻¹ : Sˣ) : S).2

theorem exists_valuationSubalgebra_dominates (R : Subalgebra k K) [IsLocalRing R] :
    ∃ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ Dominates O R := by
  let L : LocalSubring K := ⟨R.toSubring⟩
  obtain ⟨B, hle, hloc⟩ := L.exists_le_valuationSubring
  let O : Subalgebra k K := { B.toSubring with algebraMap_mem' := fun r => hle (R.algebraMap_mem r) }
  refine ⟨O, fun x => B.mem_or_inv_mem x, ⟨fun x hx => hle hx, ?_⟩⟩
  rintro x ⟨hxR, hxu⟩
  refine ⟨hle hxR, fun hu => hxu ?_⟩
  have hunit : IsUnit (Subring.inclusion hle ⟨x, hxR⟩) :=
    IsUnit.of_mul_eq_one (⟨x⁻¹, hu.2.2⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hu.2.1))
  exact ⟨hxR, hu.2.1, inv_mem_of_isUnit (hloc.map_nonunit _ hunit)⟩

theorem normalizedBlowup_of_subset_eq {V V' : PointSpace k K} (J : IdealSheaf k K) (hV : IsNormalVariety V) (hO : V' ⊆ V) :
    normalizedBlowup V' J = {R₁ ∈ normalizedBlowup V J | ∃ R ∈ V', Dominates R₁ R} := by
  ext R₁
  constructor
  · rintro ⟨R, hR, j, hj, hj0, A, hA, hs, hd⟩
    exact ⟨⟨R, hO hR, j, hj, hj0, A, hA, hs, hd⟩, R, hR, hd⟩
  · rintro ⟨⟨R₀, hR₀, j, hj, hj0, A, hA, hs, hd⟩, R, hR, hdR⟩
    obtain ⟨P, hP, hR₁⟩ := hs
    have : IsLocalRing R₁ := by rw [hR₁]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitMonomial.isLocalRing_localizationAt hP
    obtain ⟨O, hOv, hOd⟩ := exists_valuationSubalgebra_dominates R₁
    have e : R₀ = R := hV.2 R₀ hR₀ R (hO hR) O hOv (dominates_trans hOd hd) (dominates_trans hOd hdR)
    subst e
    exact ⟨R₀, hR, j, hj, hj0, A, hA, ⟨P, hP, hR₁⟩, hd⟩

theorem normalizedBlowup_congr {V : PointSpace k K} {J J' : IdealSheaf k K} (h : ∀ R ∈ V, J R = J' R) : normalizedBlowup V J = normalizedBlowup V J' := by
  ext R₁
  constructor
  · rintro ⟨R, hR, j, hj, hj0, A, hA, hs, hd⟩
    rw [h R hR] at hj hA
    exact ⟨R, hR, j, hj, hj0, A, hA, hs, hd⟩
  · rintro ⟨R, hR, j, hj, hj0, A, hA, hs, hd⟩
    rw [← h R hR] at hj hA
    exact ⟨R, hR, j, hj, hj0, A, hA, hs, hd⟩

theorem mem_piece_zero (G : TorusGrading k K 0) (x : K) : x ∈ G.pc 0 := by
  have hsup : (⨆ l : Fin 0 → ℤ, G.pc l) = G.pc 0 := by
    apply le_antisymm
    · exact iSup_le fun l => by rw [Subsingleton.elim l 0]
    · exact le_iSup (fun l : Fin 0 → ℤ => G.pc l) 0
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
  rw [hsup] at ha hb
  have hbi : b⁻¹ ∈ G.pc (-0) := G.inv 0 b hb
  have := G.mul 0 (-0) a b⁻¹ ha hbi
  rw [div_eq_mul_inv]
  simpa using this

theorem isHomogeneous_of_zero (G : TorusGrading k K 0) (A : Subalgebra k K) : G.IsHomogeneous A := by
  intro x hx
  have h1 : x ∈ G.pc 0 ⊓ Subalgebra.toSubmodule A := ⟨mem_piece_zero G x, hx⟩
  exact (le_iSup (fun l => G.pc l ⊓ Subalgebra.toSubmodule A) 0) h1

theorem isCoveredByHomogeneousCharts_of_zero (G : TorusGrading k K 0) {V W : PointSpace k K} (h : IsOpenSubspace V W) : G.IsCoveredByHomogeneousCharts V := by
  intro R hR
  obtain ⟨A, hA, hRA, hAV⟩ := h.2 R hR
  exact ⟨A, hA, isHomogeneous_of_zero G A, hRA, hAV⟩

theorem isHomogeneousIdeal_of_zero (G : TorusGrading k K 0) {V : PointSpace k K} {J : IdealSheaf k K} (h : IsCoherentIdeal V J) : G.IsHomogeneousIdeal V J := by
  intro A hA _ hAV
  obtain ⟨S, -, hSA, -, hS⟩ := h A hA hAV
  exact ⟨S, hSA, fun f _ => ⟨0, mem_piece_zero G f⟩, hS⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupGluing

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupGluing

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem isNormalVariety_of_open_in_model : IsNormalVarietyOfOpenInModel.{u} p := by
  intro K _ _ _ F _ W V hW hVW hne
  obtain ⟨J0, hJ0, rfl⟩ := hW
  have vW := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupIsVariety p) K 0 F F.X J0 F.var F.inv hJ0.1 hJ0.2.1).1
  exact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.openSubsetIsVariety p) K V _ vW hVW hne

theorem normalizedBlowup_isOpen_in_model : NormalizedBlowupOpenInModel.{u} p := by
  intro K _ _ _ F _ W V J hW hVW hJ hc
  rcases V.eq_empty_or_nonempty with hE | hne
  · refine ⟨W, hW, ?_⟩
    subst hE
    have e : normalizedBlowup (∅ : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) J = ∅ := by
      ext R; simp [normalizedBlowup]
    rw [e]
    exact ⟨Set.empty_subset _, fun R hR => by simp at hR⟩
  · obtain ⟨J0, hJ0, rfl⟩ := hW
    have vW := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupIsVariety p) K 0 F F.X J0 F.var F.inv hJ0.1 hJ0.2.1).1
    obtain ⟨hQ, heq⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.extendByClosure_isAdmissibleIdeal p) K 0 F (normalizedBlowup F.X J0) V J ⟨J0, hJ0, rfl⟩ hVW hne
      (isCoveredByHomogeneousCharts_of_zero F.G hVW) ⟨hJ, isHomogeneousIdeal_of_zero F.G hJ, hc⟩
    obtain ⟨J'', d, hJ'', hnbl, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.iteratedBlowupIsBlowup p) K 0 F J0 (extendByClosure V J) hJ0 hQ
    refine ⟨normalizedBlowup (normalizedBlowup F.X J0) (extendByClosure V J), ⟨J'', hJ'', hnbl.symm⟩, ?_⟩
    have vW' : IsNormalVariety (normalizedBlowup (normalizedBlowup F.X J0) (extendByClosure V J)) := by
      rw [← hnbl]
      exact ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupIsVariety p) K 0 F F.X J'' F.var F.inv hJ''.1 hJ''.2.1).1
    have hover : LiesOver (normalizedBlowup (normalizedBlowup F.X J0) (extendByClosure V J)) (normalizedBlowup F.X J0) := by
      rintro R' ⟨R, hR, -, -, -, -, -, -, hd⟩
      exact ⟨R, hR, hd⟩
    have hcong : normalizedBlowup V J = normalizedBlowup V (extendByClosure V J) := normalizedBlowup_congr fun R hR => (heq R hR).symm
    rw [hcong, normalizedBlowup_of_subset_eq _ vW hVW.1]
    exact ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p).preim vW' vW hover hVW).1

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
