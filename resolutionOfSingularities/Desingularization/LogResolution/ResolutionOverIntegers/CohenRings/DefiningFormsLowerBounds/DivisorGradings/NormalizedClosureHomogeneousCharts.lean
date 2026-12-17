import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormalizationOfAffineChartMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DominationNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LocalSubalgebraPreimage
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueComposites
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.FiberResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TowerResidueMapPieces
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TowerResidueMapCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueMapsPreserveWeights
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormalizedClosureMembership
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {L M : Type u} [Field L] [Algebra Λ L] [FaithfulSMul Λ L] [Field M]
  [Algebra Λ M] [FaithfulSMul Λ M] {V : PointSpace Λ L} {ξ : Subalgebra Λ L} {φ : ξ →ₐ[Λ] M}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.exists_point_le_of_mem_spec_normalization_map (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hNF : NormalizationFinite Λ) (hVv : IsNormalVariety V) (hξ : ξ ∈ V)
    (hs : Function.Surjective φ) (hker : ∀ y : ξ, φ y = 0 ↔ ¬ IsUnitIn ξ (y : L))
    {A : Subalgebra Λ L} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAV : spec A ⊆ V) (hAξ : A ≤ ξ)
    {S : Subalgebra Λ M} (hS : S ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization ((A.comap ξ.val).map φ))) :
    ∃ R ∈ V, R ≤ ξ ∧ ∀ chart, R ∈ spec chart →
      chart ≤ ξ ∧ S ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization ((chart.comap ξ.val).map φ)) := by
  have hξA : ξ ∈ spec A := hV.chart_mem hVv hAV hξ hAξ
  have hN := isNormalAffineChart_normalization_map_of_isLocalizationOf hB hNF hs hker hA (hB.spec_iff.1 hξA).2
  obtain ⟨hSl, hSN⟩ := hB.spec_iff.1 hS
  have hSn : IsNormal S := (hB.pt ⟨_, hN, hS⟩).2.1
  have hSg : IsLocalSubalgebra (preimageIn ξ φ S) := isLocalSubalgebra_preimageIn hker hSl
  have hAS : A ≤ preimageIn ξ φ S := fun y hy =>
    mem_preimageIn.2 ⟨⟨y, hAξ hy⟩, hSN.1 (le_normalization _ ⟨⟨y, hAξ hy⟩, hy, rfl⟩), rfl⟩
  obtain ⟨R, ⟨hRA, hdom⟩, -⟩ := hB.centre hSg hAS
  have hRV : R ∈ V := hAV hRA
  have hRξ : R ≤ ξ := hdom.1.trans (comp_le _ _ _)
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  refine ⟨R, hRV, hRξ, fun chart hRA0 => ?_⟩
  have hlocR : IsLocalizationOf chart R := (hB.spec_iff.1 hRA0).2
  have hA0R : chart ≤ R := hlocR.1
  refine ⟨hA0R.trans hRξ, ?_⟩
  have hval : ∀ x (hx : x ∈ R), φ ⟨x, hRξ hx⟩ ∈ S := by
    intro x hx
    obtain ⟨y, hyS, hy⟩ := mem_preimageIn.1 (hdom.1 hx)
    have e : y = ⟨x, hRξ hx⟩ := Subtype.ext hy
    rw [← e]; exact hyS
  have hCS : (chart.comap ξ.val).map φ ≤ S := by
    rintro _ ⟨x, hx, rfl⟩; exact hval (x : L) (hA0R hx)
  have hunit : ∀ b (hb : b ∈ R), IsUnitIn R b → IsUnitIn S (φ ⟨b, hRξ hb⟩) := by
    intro b hb hU
    have hUc : IsUnitIn (preimageIn ξ φ S) b := ⟨hdom.1 hU.1, hU.2.1, hdom.1 hU.2.2⟩
    exact (isUnitIn_preimageIn_iff hker (hval b hb)).1 hUc
  have hfrac : ∀ c ∈ (A.comap ξ.val).map φ,
      ∃ e ∈ QuasiProjectiveNormalizedBlowup.unitsAtSubmonoid hB ((chart.comap ξ.val).map φ) S, e * c ∈ (chart.comap ξ.val).map φ := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha, b, hb, hbU, hyab⟩ := hlocR.2 _ (hAR hy)
    refine ⟨φ ⟨b, hRξ (hA0R hb)⟩, ⟨⟨⟨b, hRξ (hA0R hb)⟩, hb, rfl⟩, hunit b (hA0R hb) hbU⟩,
      ⟨⟨a, hRξ (hA0R ha)⟩, ha, ?_⟩⟩
    show φ ⟨a, hRξ (hA0R ha)⟩ = φ ⟨b, hRξ (hA0R hb)⟩ * φ y
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    show a = b * (y : L)
    have hyab' : (y : L) = a / b := hyab
    rw [hyab']; field_simp [hbU.2.1]
  have hnorm := fun y (hy : y ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization ((A.comap ξ.val).map φ)) =>
    QuasiProjectiveNormalizedBlowup.exists_isUnitIn_mul_mem_normalization hB hfrac hy
  exact hB.spec_iff.2 ⟨hSl, QuasiProjectiveNormalizedBlowup.isLocalizationOf_normalization hB hCS hSn hSN hnorm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.isHomogeneous_map_comap {j : ℕ} (G : TorusGrading Λ L j) (G' : TorusGrading Λ M j)
    (hw : ∀ l (x : ξ), (x : L) ∈ G.pc l → φ x ∈ G'.pc l) {A : Subalgebra Λ L} (hAξ : A ≤ ξ) (hA : G.IsHomogeneous A) :
    G'.IsHomogeneous ((A.comap ξ.val).map φ) := by
  have key : ∀ x ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A, ∃ h : x ∈ ξ,
      φ ⟨x, h⟩ ∈ ⨆ l, G'.pc l ⊓ Subalgebra.toSubmodule ((A.comap ξ.val).map φ) := by
    intro x hx
    refine Submodule.iSup_induction _ (motive := fun x => ∃ h : x ∈ ξ,
      φ ⟨x, h⟩ ∈ ⨆ l, G'.pc l ⊓ Subalgebra.toSubmodule ((A.comap ξ.val).map φ)) hx
      (fun l x hx => ?_) ⟨ξ.zero_mem, ?_⟩ (fun x y hx hy => ?_)
    · obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hx
      refine ⟨hAξ h2, Submodule.mem_iSup_of_mem l (Submodule.mem_inf.2 ⟨hw l _ h1, ?_⟩)⟩
      exact ⟨⟨x, hAξ h2⟩, h2, rfl⟩
    · have : (⟨0, ξ.zero_mem⟩ : ξ) = 0 := rfl
      rw [this, map_zero]; exact Submodule.zero_mem _
    · obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hy1, hy2⟩ := hy
      refine ⟨ξ.add_mem hx1 hy1, ?_⟩
      have : (⟨x + y, ξ.add_mem hx1 hy1⟩ : ξ) = ⟨x, hx1⟩ + ⟨y, hy1⟩ := rfl
      rw [this, map_add]; exact Submodule.add_mem _ hx2 hy2
  intro z hz
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨h, hφ⟩ := key _ (hA hy)
  exact hφ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.isCoveredByHomogeneousCharts_normalizedClosure (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hNF : NormalizationFinite Λ) (hNI : NormalizationInvariant Λ) {j : ℕ}
    (G : TorusGrading Λ L j) (G' : TorusGrading Λ M j) (hVv : IsNormalVariety V) (hVinv : G.IsCoveredByHomogeneousCharts V) (hξ : ξ ∈ V)
    (hs : Function.Surjective φ) (hker : ∀ y : ξ, φ y = 0 ↔ ¬ IsUnitIn ξ (y : L))
    (hw : ∀ l (x : ξ), (x : L) ∈ G.pc l → φ x ∈ G'.pc l) : G'.IsCoveredByHomogeneousCharts (normalizedClosure V ξ φ) := by
  rintro S ⟨A, hA, hAV, hAξ, hS⟩
  obtain ⟨R, hRV, -, hch⟩ := exists_point_le_of_mem_spec_normalization_map hB hV hNF hVv hξ hs hker hA hAV hAξ hS
  obtain ⟨chart, hA0, hInv, hRA0, hA0V⟩ := hVinv R hRV
  obtain ⟨hA0ξ, hS0⟩ := hch chart hRA0
  have hloc : IsLocalizationOf chart ξ := (hB.spec_iff.1 (hV.chart_mem hVv hA0V hξ hA0ξ)).2
  refine ⟨_, isNormalAffineChart_normalization_map_of_isLocalizationOf hB hNF hs hker hA0 hloc, ?_, hS0, fun S' hS' => ⟨chart, hA0, hA0V, hA0ξ, hS'⟩⟩
  exact hNI (isHomogeneous_map_comap G G' hw hA0ξ hInv) (fg_map_comap φ hA0.1 hA0ξ) (isFractionField_map_comap hs hker hloc)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.normalizedClosure_nonempty (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hNF : NormalizationFinite Λ) (hVv : IsNormalVariety V) (hξ : ξ ∈ V)
    (hs : Function.Surjective φ) (hker : ∀ y : ξ, φ y = 0 ↔ ¬ IsUnitIn ξ (y : L)) :
    (normalizedClosure V ξ φ).Nonempty := by
  obtain ⟨A, hA, hξA, hAV⟩ := hV.pt hVv hξ
  have hloc : IsLocalizationOf A ξ := (hB.spec_iff.1 hξA).2
  have hC := isNormalAffineChart_normalization_map_of_isLocalizationOf hB hNF hs hker hA hloc
  exact ⟨⊤, A, hA, hAV, hloc.1, hB.top hC.2.1⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap
