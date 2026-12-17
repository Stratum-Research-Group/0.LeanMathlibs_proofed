import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LocalSubalgebraPreimage
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DominationNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {L K' M : Type u} [Field L] [Algebra Λ L] [FaithfulSMul Λ L]
  [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K'] [Field M] [Algebra Λ M] [FaithfulSMul Λ M]
  {V : PointSpace Λ L} {η ξ : Subalgebra Λ L} (h : ξ ≤ η) {ρ : η →ₐ[Λ] K'} {ρX : imageInResidueField η ρ ξ →ₐ[Λ] M}
  {X' : PointSpace Λ K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure.compositeResidueMap_apply (x : ξ) :
    compositeResidueMap h ρ ρX x = ρX ⟨ρ ⟨(x : L), h x.2⟩, mem_imageInResidueField.2 ⟨⟨x, h x.2⟩, x.2, rfl⟩⟩ := rfl

include h in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure.imageInResidueField_mem_spec_of_le (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hVv : IsNormalVariety V) (hξ : ξ ∈ V)
    (hρk : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L))
    (hXk : ∀ x : imageInResidueField η ρ ξ, ρX x = 0 ↔ ¬ IsUnitIn (imageInResidueField η ρ ξ) (x : K'))
    (hX' : X' ⊆ {R' | ∃ R ∈ V, R ≤ η ∧ R' = imageInResidueField η ρ R}) {A' : Subalgebra Λ K'}
    (hA'X : spec A' ⊆ X') (hA'le : A' ≤ imageInResidueField η ρ ξ) : imageInResidueField η ρ ξ ∈ spec A' := by
  have hloc := isLocalSubalgebra_of_map_eq_zero_iff ρX hXk
  obtain ⟨R'', ⟨hR'', hdom⟩, -⟩ := hB.centre hloc hA'le
  obtain ⟨R, hR, hRη, rfl⟩ := hX' (hA'X hR'')
  have e := eq_of_dominates_imageInResidueField hB hV hVv h hρk hξ hR hRη hloc hdom
  rw [e] at hR''
  exact hR''

include h in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure.isNormalAffineChart_normalization_map_of_spec_subset (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hNF : NormalizationFinite Λ) (hVv : IsNormalVariety V) (hξ : ξ ∈ V)
    (hρk : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) (hXs : Function.Surjective ρX)
    (hXk : ∀ x : imageInResidueField η ρ ξ, ρX x = 0 ↔ ¬ IsUnitIn (imageInResidueField η ρ ξ) (x : K'))
    (hX' : X' ⊆ {R' | ∃ R ∈ V, R ≤ η ∧ R' = imageInResidueField η ρ R}) {A' : Subalgebra Λ K'} (hA' : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A')
    (hA'X : spec A' ⊆ X') (hA'le : A' ≤ imageInResidueField η ρ ξ) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization ((A'.comap (imageInResidueField η ρ ξ).val).map ρX)) :=
  isNormalAffineChart_normalization_map_of_isLocalizationOf hB hNF hXs hXk hA' (hB.spec_iff.1 (imageInResidueField_mem_spec_of_le h hB hV hVv hξ hρk hXk hX' hA'X hA'le)).2

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure
