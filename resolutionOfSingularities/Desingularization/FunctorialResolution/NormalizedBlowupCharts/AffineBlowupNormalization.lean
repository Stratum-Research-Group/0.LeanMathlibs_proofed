import Desingularization.FunctorialResolution.NormalizedBlowupCharts.NonZeroDivisors
import Desingularization.FunctorialResolution.IntegralClosurePowers.BlowupChartData.BlowupChartData
import Desingularization.FunctorialResolution.CanonicalBlowupTower.IdealSheafExtensionality
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Blowup

universe u

namespace Desingularization.FunctorialResolution.NormalizedBlowupCharts

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.Ingredients

theorem exists_normalization_to_affineBlowup_of_ideal_eq {X N : Scheme.{u}} [IsAffine X] (π : N ⟶ X) (I : Ideal Γ(X, ⊤))
    (h : IsNormalizedBlowup π (Scheme.IdealSheafData.ofIdealTop I)) (J : Ideal Γ(X, ⊤))
    (hJ : (Scheme.IdealSheafData.ofIdealTop I).ideal ⟨⊤, isAffineOpen_top X⟩ = J) :
    ∃ μ : N ⟶ Desingularization.Blowup.affineBlowup J, IsNormalization μ ∧ μ ≫ Desingularization.Blowup.AffineBlowup.toSpec J ≫ (isAffineOpen_top X).fromSpec = π := by
  obtain ⟨B, b, ν, hb, hνb, hfin, hnorm, U, hU, hiso, hpre⟩ := h
  have hb' : Desingularization.Blowup.IsBlowupAlongIdealSheaf b (Scheme.IdealSheafData.ofIdealTop I) := hb
  have hcomap : (Scheme.IdealSheafData.ofIdealTop I).comap X.isoSpec.inv =
      Desingularization.Blowup.specIdealSheaf J := by
    have hc := Desingularization.FunctorialResolution.IntegralClosurePowers.comap_fromSpec_eq_specIdealSheaf
      (Scheme.IdealSheafData.ofIdealTop I) (isAffineOpen_top X)
    rw [IsAffineOpen.fromSpec_top] at hc
    rw [hc, hJ]
  have h2 := hb'.comp_iso_hom X.isoSpec
  rw [hcomap] at h2
  obtain ⟨f, hf⟩ := h2.exists_iso (Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec J)
  refine ⟨ν ≫ f.hom, CanonicalBlowupTower.isNormalization_comp_iso ⟨hfin, hnorm, U, hU, hiso, hpre⟩ f, ?_⟩
  rw [IsAffineOpen.fromSpec_top, Category.assoc, reassoc_of% hf, Iso.hom_inv_id, Category.comp_id, hνb]

theorem exists_normalization_to_affineBlowup {X N : Scheme.{u}} [IsAffine X] (π : N ⟶ X) (I : Ideal Γ(X, ⊤))
    (h : IsNormalizedBlowup π (Scheme.IdealSheafData.ofIdealTop I)) (J : Ideal Γ(X, ⊤)) (hJ : I = J) :
    ∃ μ : N ⟶ Desingularization.Blowup.affineBlowup J, IsNormalization μ ∧ μ ≫ Desingularization.Blowup.AffineBlowup.toSpec J ≫ (isAffineOpen_top X).fromSpec = π := by
  subst hJ
  refine exists_normalization_to_affineBlowup_of_ideal_eq π I h I ?_
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  simp

end Desingularization.FunctorialResolution.NormalizedBlowupCharts
