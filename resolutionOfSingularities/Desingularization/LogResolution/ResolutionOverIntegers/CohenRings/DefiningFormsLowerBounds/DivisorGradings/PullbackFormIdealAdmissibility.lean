import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.HomogeneousChartOfNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueFieldProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PullbackAlongAsSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PreimageSubalgebraBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.RadiusTorsorInBlowupModel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.TorsorBoundaryIdealPowers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.FiberResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PullbackAlongCoherence
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField
universe u

namespace ImageInResidueField
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField.tower_torusCoordinates_last (D : DivisorConstructionData Λ p e t) : D.XT.torusCoordinates (D.j + 1) (Fin.last D.j) = D.XT.T D.j := by
  simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower.torusCoordinates]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField.torusCoordinates_last_eq_torsorCoordinate (D : DivisorConstructionData Λ p e t) : D.torusCoordinates (Fin.last D.j) = D.Tp := by
  simp [DivisorConstructionData.torusCoordinates]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField.exists_fiberResidueMap_torsorCoordinate (D : DivisorConstructionData Λ p e t) (P : DivisorPointData D) : ∃ h : D.Tp ∈ P.ξ, P.fiberResidueMap ⟨D.Tp, h⟩ = D.XT.T D.j := by
  obtain ⟨h, he⟩ := P.agreeT (Fin.last D.j)
  have h2 : P.fiberResidueMap ⟨D.torusCoordinates (Fin.last D.j), P.Tξ _⟩ = D.XT.torusCoordinates (D.j + 1) (Fin.last D.j) := by
    rw [FiberResidueMap.fiberResidueMap_apply]; exact he
  rw [tower_torusCoordinates_last] at h2
  have hT : D.Tp ∈ P.ξ := torusCoordinates_last_eq_torsorCoordinate D ▸ P.Tξ (Fin.last D.j)
  refine ⟨hT, ?_⟩
  rw [← h2]
  congr 1
  exact Subtype.ext (torusCoordinates_last_eq_torsorCoordinate D).symm

end ImageInResidueField

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.pullbackFormIdealIsAdmissible_of_residueMapsPreserveWeights (hb : ChartAxioms Λ) (hv : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hgr : GradingProperties Λ) (hnf : NormalizationFinite Λ) (hni : NormalizationInvariant Λ)
    (hE : ResidueMapsPreserveWeights Λ p κ red s t φ) : PullbackFormIdealIsAdmissible Λ p κ red s t φ := by
  intro hmb
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum.of_frobeniusLiftBase hmb; haveI := hmb.isDomain; haveI := hmb.isNoetherianRing_of_frobeniusLiftBase; haveI := hmb.charZero
  intro D P
  have hker := FiberResidueMap.fiberResidueMap_eq_zero_iff P
  have hsurj := FiberResidueMap.fiberResidueMap_surjective P
  obtain ⟨hJi, hJinv, hJc⟩ := D.q
  have hXX : IsOpenSubspace D.Hp.F.X D.Hp.F.X := ⟨subset_rfl, fun _ hR => hv.pt D.Hp.F.var hR⟩
  have h1 : (1 : D.Hp.K) ∈ radicalIn P.ξ (D.JJ P.ξ) :=
    hJc P.ξ P.ξmem (Submodule.subset_span ⟨P.ξ, P.ξmem, RadiusTorsor.dominates_refl _, P.ξoff⟩)
  obtain ⟨hIdl, hInv⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField.isCoherentIdeal_pullbackAlong hb hv hI hgr hnf hni hker hsurj D.Hp.F.var P.ξmem D.Hp.F.inv
    (hE hmb D P).2 hJi hJinv h1
  refine ⟨hIdl, hInv, ?_⟩
  obtain ⟨hT, hTe⟩ := ImageInResidueField.exists_fiberResidueMap_torsorCoordinate D P
  rintro R ⟨A₀, hA₀, hA₀X, hA₀ξ, hR⟩
  have hRl : IsLocalSubalgebra R := (hb.spec_iff.1 hR).1
  have hQl := isLocalRing_comap hker hRl
  have hA₀Q := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField.le_preimageSubalgebra_of_imageInResidueField_le hA₀ξ ((RadiusTorsor.le_normalization _).trans (RadiusTorsor.le_of_mem_spec hR))
  obtain ⟨R₁, ⟨hR₁A, hd₁⟩, -⟩ := hb.centre hQl hA₀Q
  have hR₁X := hA₀X hR₁A
  have hR₁Q : R₁ ≤ preimageSubalgebra P.fiberResidueMap R := hd₁.1
  have hTπ := (boundaryIdeal_generated_by_pow_of_isTorsorOf hb hv hI D.isRadiusTorsorFrame hR₁X).2
  obtain ⟨-, n, hn⟩ := hJc R₁ hR₁X (Submodule.subset_span ⟨R₁, hR₁X, RadiusTorsor.dominates_refl _, hTπ⟩)
  have hJξ : D.JJ R₁ ⊆ P.ξ := fun x hx => (hR₁Q.trans comap_le) ((hI.at_pt hXX hJi hR₁X).1 hx)
  obtain ⟨hm, hρm⟩ := map_mem_spanIn_image_of_mem_spanIn hR₁Q hJξ hn
  have hgen : spanIn R {z | ∃ y : P.ξ, (y : D.Hp.K) ∈ D.JJ R₁ ∧ z = P.fiberResidueMap y} ⊆
      pullbackAlong D.Hp.F.X P.ξ P.fiberResidueMap D.JJ R := by
    intro z hz
    refine (Submodule.span_mono ?_) hz
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨y, R₁, hR₁X, hR₁Q.trans comap_le, hy, fun w hw => ?_, rfl⟩
    obtain ⟨_, h'⟩ := mem_comap.1 (hR₁Q hw); exact h'
  have hτ : (D.XT.T D.j ^ D.S.radiusExponent) ^ n ∈ pullbackAlong D.Hp.F.X P.ξ P.fiberResidueMap D.JJ R := by
    have he : P.fiberResidueMap ⟨(D.Tp ^ D.S.radiusExponent) ^ n, hm⟩ = (D.XT.T D.j ^ D.S.radiusExponent) ^ n := by
      rw [← hTe, ← map_pow, ← map_pow]; rfl
    rw [← he]; exact hgen hρm
  refine spanIn_subset_radical_of_subset ?_
  rintro f ⟨R₂, hR₂X, hd, hf⟩
  obtain ⟨c, hc, rfl⟩ := (boundaryIdeal_generated_by_pow_of_isTorsorOf hb hv hI (D.XT.isRadiusTorsorFrame D.j) hR₂X).1 f hf
  have hXX₂ : IsOpenSubspace (D.XT.FX (D.j + 1)).X (D.XT.FX (D.j + 1)).X :=
    ⟨subset_rfl, fun _ hR => hv.pt (D.XT.FX (D.j + 1)).var hR⟩
  have hτR₂ : D.XT.T D.j ^ D.S.radiusExponent ∈ R₂ :=
    (hI.at_pt hXX₂ (D.XT.FX (D.j + 1)).idl hR₂X).1 (boundaryIdeal_generated_by_pow_of_isTorsorOf hb hv hI (D.XT.isRadiusTorsorFrame D.j) hR₂X).2
  refine ⟨hd.1 (R₂.mul_mem hc hτR₂), n, ?_⟩
  rw [mul_pow]
  have hcn : c ^ n ∈ R := hd.1 (R₂.pow_mem hc n)
  exact Submodule.smul_mem _ (⟨_, hcn⟩ : R) (Submodule.subset_span hτ)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
