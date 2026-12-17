import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LocalSubalgebraPreimage
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {F F₂ : Type u} [Field F] [Algebra Λ F] [FaithfulSMul Λ F]
  [Field F₂] [Algebra Λ F₂] [FaithfulSMul Λ F₂]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure.le_normalization (A : Subalgebra Λ F) : A ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A := fun x hx =>
  Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure.isLocalSubalgebra_of_mem (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) {V : PointSpace Λ F} (hVv : IsNormalVariety V) {R : Subalgebra Λ F}
    (hR : R ∈ V) : IsLocalSubalgebra R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hVv hR
  exact (hB.pt ⟨A, hA, hRA⟩).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure.mem_spec_of_imageInResidueField_le (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) {V : PointSpace Λ F} (hVv : IsNormalVariety V) {η ξ R : Subalgebra Λ F}
    (hξη : ξ ≤ η) {φ : η →ₐ[Λ] F₂} (hker : ∀ y : η, φ y = 0 ↔ ¬ IsUnitIn η (y : F)) (hξ : ξ ∈ V) (hR : R ∈ V)
    (hRη : R ≤ η) (hloc : IsLocalSubalgebra (imageInResidueField η φ ξ)) (hle : imageInResidueField η φ R ≤ imageInResidueField η φ ξ) : ξ ∈ spec R := by
  have hSg : IsLocalSubalgebra (preimageIn η φ (imageInResidueField η φ ξ)) := isLocalSubalgebra_preimageIn hker hloc
  have hRS : R ≤ preimageIn η φ (imageInResidueField η φ ξ) := fun x hx =>
    mem_preimageIn.2 ⟨⟨x, hRη hx⟩, hle (mem_imageInResidueField.2 ⟨_, hx, rfl⟩), rfl⟩
  obtain ⟨R1, ⟨hR1, hdom1⟩, -⟩ := hB.centre hSg hRS
  have hR1V : R1 ∈ V := ((hV.gen hVv hR).1 hR1).1
  have hdomξ := dominates_comp hker hξη (isLocalSubalgebra_of_mem hB hV hVv hξ) le_rfl subset_rfl
  have e := hV.dom_eq hVv hR1V hξ hSg hdom1 hdomξ
  rw [e] at hR1
  exact hR1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure.eq_of_dominates_imageInResidueField (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) {V : PointSpace Λ F} (hVv : IsNormalVariety V) {η ξ R : Subalgebra Λ F}
    (hξη : ξ ≤ η) {φ : η →ₐ[Λ] F₂} (hker : ∀ y : η, φ y = 0 ↔ ¬ IsUnitIn η (y : F)) (hξ : ξ ∈ V) (hR : R ∈ V)
    (hRη : R ≤ η) (hloc : IsLocalSubalgebra (imageInResidueField η φ ξ)) (hD : Dominates (imageInResidueField η φ ξ) (imageInResidueField η φ R)) : R = ξ := by
  have hSg : IsLocalSubalgebra (preimageIn η φ (imageInResidueField η φ ξ)) := isLocalSubalgebra_preimageIn hker hloc
  have h1 := dominates_comp hker hRη (isLocalSubalgebra_of_mem hB hV hVv hR) hD.1 hD.2
  have h2 := dominates_comp hker hξη (isLocalSubalgebra_of_mem hB hV hVv hξ) le_rfl subset_rfl
  exact hV.dom_eq hVv hR hξ hSg h1 h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure.isNormalAffineChart_normalization_map_of_isLocalizationOf (hB : ChartAxioms Λ) (hNF : NormalizationFinite Λ) {P A : Subalgebra Λ F} {φ : P →ₐ[Λ] F₂}
    (hs : Function.Surjective φ) (hker : ∀ y : P, φ y = 0 ↔ ¬ IsUnitIn P (y : F)) (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A)
    (hAP : IsLocalizationOf A P) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization ((A.comap P.val).map φ)) :=
  (hNF (fg_map_comap φ hA.1 hAP.1) (isFractionField_map_comap hs hker hAP)).1

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure
