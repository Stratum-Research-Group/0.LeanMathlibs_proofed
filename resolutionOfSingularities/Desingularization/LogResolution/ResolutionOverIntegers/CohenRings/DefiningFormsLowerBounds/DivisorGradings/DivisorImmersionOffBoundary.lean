import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorBirationalOntoImage
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.AmbientPointGeneration
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueTorsorCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorPointDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueFieldPreimage
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorPointCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.AmbientPointDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.pullback_torsorFrame_subset (hV : VarietyProperties Λ) (D : DivisorConstructionData Λ p e t) (R₁ : Subalgebra Λ D.Hp.K) :
    pullback D.Hp.F.X D.Hp.F.π R₁ ⊆ (R₁ : Set D.Hp.K) :=
  spanIn_subset (fun _ ⟨_, hR₂, hd, hf⟩ => hd.1 (idealSheaf_apply_subset hV D.Hp.F.var D.Hp.F.idl hR₂ hf))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.exists_ambientPoint_isLocalizationOf_adjoin (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hN : NormalizedBlowupProperties Λ) (hT : RadiusTorsorLocallyLaurentOffBoundary Λ) {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D)
    {R : Subalgebra Λ P.K'} (hR : R ∈ P.divisorSpace) (h1 : (1 : P.K') ∈ P.boundaryIdeal R) :
    ∃ RY ∈ D.S.FY.X, ∃ _ : RY ≤ P.ηY,
      IsLocalizationOf (Algebra.adjoin Λ ({z | ∃ x : P.ηY, (x : D.S.KY) ∈ RY ∧ z = P.ρY x} ∪ Set.range P.torusCoordinate ∪
        Set.range (fun i => (P.torusCoordinate i)⁻¹))) R := by
  obtain ⟨R₀, h0, hle, rfl, _⟩ := hR
  have hR0loc := isLocalSubalgebra_of_mem_normalizedBlowup hB h0
  have hRloc := isLocalSubalgebra_imageInResidueField P.ker hR0loc hle
  have h1' : (1 : P.K') ∈ spanIn (imageInResidueField P.η P.ρ R₀) {z | ∃ x : P.η, ∃ R₁ ∈ D.blowupSpace, R₁ ≤ P.η ∧
      (x : D.Hp.K) ∈ pullback D.Hp.F.X D.Hp.F.π R₁ ∧ (∀ y : P.η, (y : D.Hp.K) ∈ R₁ → P.ρ y ∈ imageInResidueField P.η P.ρ R₀) ∧
      z = P.ρ x} := h1
  have hex : ∃ z ∈ {z | ∃ x : P.η, ∃ R₁ ∈ D.blowupSpace, R₁ ≤ P.η ∧
      (x : D.Hp.K) ∈ pullback D.Hp.F.X D.Hp.F.π R₁ ∧ (∀ y : P.η, (y : D.Hp.K) ∈ R₁ → P.ρ y ∈ imageInResidueField P.η P.ρ R₀) ∧
      z = P.ρ x}, z ∉ nonUnitsIn (imageInResidueField P.η P.ρ R₀) := by
    by_contra hcon
    push Not at hcon
    exact one_not_mem_nonUnitsIn _ (mem_nonUnitsIn_of_mem_spanIn hB hRloc hcon h1')
  obtain ⟨_, ⟨x, R₁, hR₁, hR₁η, hxp, hR₁R, rfl⟩, hxn⟩ := hex
  have hxR₁ : (x : D.Hp.K) ∈ R₁ := pullback_torsorFrame_subset hV D R₁ hxp
  have hxu : IsUnitIn (imageInResidueField P.η P.ρ R₀) (P.ρ x) := isUnitIn_of_not_mem_nonUnitsIn (hR₁R x hxR₁) hxn
  have hSloc := isLocalSubalgebra_preimage P.ker hRloc
  have hSd := dominates_preimage_imageInResidueField P.ker hR0loc hle
  have hR₁S : R₁ ≤ preimage P.η P.ρ (imageInResidueField P.η P.ρ R₀) := fun y hy => mem_preimage ⟨y, hR₁η hy⟩ (hR₁R _ hy)
  have hVL : IsNormalVariety D.blowupSpace := (hN.var D.Hp.F.var D.q.1).1
  have hR₁0 : R₁ ≤ R₀ := le_of_dominates hB hV hVL h0 hR₁ hSloc hSd hR₁S
  have hxS : IsUnitIn (preimage P.η P.ρ (imageInResidueField P.η P.ρ R₀)) (x : D.Hp.K) :=
    (isUnitIn_preimage_iff P.ker x (hR₁R x hxR₁)).2 hxu
  have hf : ∃ f ∈ {f | ∃ R₂ ∈ D.Hp.F.X, Dominates R₁ R₂ ∧ f ∈ D.Hp.F.π R₂}, f ∉ nonUnitsIn R₀ := by
    by_contra hcon
    push Not at hcon
    have hx0 : (x : D.Hp.K) ∈ nonUnitsIn R₀ := mem_nonUnitsIn_of_mem_spanIn hB hR0loc hcon (mem_spanIn_of_le_of_mem hR₁0 hxp)
    exact (hSd.2 hx0).2 hxS
  obtain ⟨f, ⟨R₂, hR₂, hd₁₂, hfπ⟩, hfn⟩ := hf
  have hf0 : f ∈ R₀ := hR₁0 (hd₁₂.1 (idealSheaf_apply_subset hV D.Hp.F.var D.Hp.F.idl hR₂ hfπ))
  obtain ⟨hR0X, hR0off⟩ := mem_space_and_one_mem_boundaryIdeal_of_isUnitIn hB hV D h0 hR₂ (hd₁₂.1.trans hR₁0) hfπ (isUnitIn_of_not_mem_nonUnitsIn hf0 hfn)
  obtain ⟨RY, hRYm, hRY, hxY, hTi, hGenerates⟩ := exists_ambientPoint_generates_of_one_mem_boundaryIdeal hB hV hT P hR0X hR0off hle
  refine ⟨RY, hRYm, hRY, ?_⟩
  have hBR : Algebra.adjoin Λ ({z | ∃ x : P.ηY, (x : D.S.KY) ∈ RY ∧ z = P.ρY x} ∪ Set.range P.torusCoordinate ∪
      Set.range (fun i => (P.torusCoordinate i)⁻¹)) ≤ imageInResidueField P.η P.ρ R₀ := by
    rw [Algebra.adjoin_le_iff]
    rintro c ((⟨y, hy, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · obtain ⟨h, hρ⟩ := P.ρYeq y
      show P.ρY y ∈ imageInResidueField P.η P.ρ R₀
      rw [hρ]; exact mem_imageInResidueField.2 ⟨_, hxY ⟨y, P.ηYle y.2⟩ hy, rfl⟩
    · exact mem_imageInResidueField.2 ⟨_, (hTi i).1, rfl⟩
    · obtain ⟨h, hρ⟩ := residue_torsorCoordinates_inv P i
      exact mem_imageInResidueField.2 ⟨⟨_, h⟩, (hTi i).2, hρ⟩
  refine ⟨hBR, fun r hr => ?_⟩
  obtain ⟨z, hz, rfl⟩ := mem_imageInResidueField.1 hr
  exact hGenerates (fractionsWithUnitDenominator _ (imageInResidueField P.η P.ρ R₀))
    (fun y hy => mem_localizedSubalgebra_of_mem (Algebra.subset_adjoin (Or.inl (Or.inl ⟨y, hy, rfl⟩))))
    (fun i => ⟨mem_localizedSubalgebra_of_mem (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))),
      mem_localizedSubalgebra_of_mem (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))⟩)
    (fun a ha b hb hu => mul_inv_mem_localizedSubalgebra ha hb hu) z hz

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra
universe u
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.divisorMapToAmbientIsImmersionOffBoundary_of_chartAxioms (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hN : NormalizedBlowupProperties Λ) (hT : RadiusTorsorLocallyLaurentOffBoundary Λ) : DivisorMapToAmbientIsImmersionOffBoundary Λ p κ red s t φ :=
  fun _ _ P => ⟨fun _ hR => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.exists_ambientPoint_dominated_of_mem_divisorSpace hB hV P hR, fun _ hR h1 => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.exists_ambientPoint_isLocalizationOf_adjoin hB hV hN hT P hR h1⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
