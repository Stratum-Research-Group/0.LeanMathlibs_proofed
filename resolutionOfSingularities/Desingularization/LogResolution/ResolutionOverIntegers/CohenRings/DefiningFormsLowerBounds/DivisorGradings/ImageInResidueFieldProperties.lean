import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PreimageSubalgebraBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.RadiusTorsorInBlowupModel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PullbackAlongAsSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {L M : Type u} [Field L] [Algebra Λ L] [Field M] [Algebra Λ M]
  {ξ : Subalgebra Λ L} {ρ : ξ →ₐ[Λ] M}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField.imageInResidueField_eq_range {A : Subalgebra Λ L} (hAξ : A ≤ ξ) :
    imageInResidueField ξ ρ A = (ρ.comp (Subalgebra.inclusion hAξ)).range := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a, hAξ a.2⟩, a.2, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField.imageInResidueField_fg {A : Subalgebra Λ L} (hAξ : A ≤ ξ) (hA : A.FG) : (imageInResidueField ξ ρ A).FG := by
  rw [imageInResidueField_eq_range hAξ, ← Algebra.map_top]
  exact ((Subalgebra.fg_top A).2 hA).map _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField.map_mem_imageInResidueField {A : Subalgebra Λ L} (hAξ : A ≤ ξ) {a : L} (ha : a ∈ A) : ρ ⟨a, hAξ ha⟩ ∈ imageInResidueField ξ ρ A :=
  ⟨⟨a, hAξ ha⟩, ha, rfl⟩

variable [FaithfulSMul Λ L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField.isFractionField_imageInResidueField (hb : ChartAxioms Λ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) (hsurj : Function.Surjective ρ)
    {A : Subalgebra Λ L} (hAξ : A ≤ ξ) (hξA : ξ ∈ spec A) : IsFractionField (imageInResidueField ξ ρ A) := by
  intro z
  obtain ⟨x, rfl⟩ := hsurj z
  obtain ⟨-, hloc⟩ := hb.spec_iff.1 hξA
  obtain ⟨a, ha, b, hb', hU, hx⟩ := hloc.2 x x.2
  have hρb : ρ ⟨b, hAξ hb'⟩ ≠ 0 := by
    intro h0
    exact ((hker _).1 h0) hU
  refine ⟨ρ ⟨a, hAξ ha⟩, map_mem_imageInResidueField hAξ ha, ρ ⟨b, hAξ hb'⟩, map_mem_imageInResidueField hAξ hb', hρb, ?_⟩
  rw [eq_div_iff hρb, ← map_mul]
  congr 1
  ext
  show (x : L) * b = a
  rw [hx, div_mul_cancel₀ _ hU.2.1]

variable [FaithfulSMul Λ M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField.isNormalAffineChart_normalization_imageInResidueField (hb : ChartAxioms Λ) (hv : VarietyProperties Λ) (hnf : NormalizationFinite Λ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L))
    (hsurj : Function.Surjective ρ) {X : PointSpace Λ L} (hX : IsNormalVariety X) (hξX : ξ ∈ X) {A : Subalgebra Λ L}
    (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAX : spec A ⊆ X) (hAξ : A ≤ ξ) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (normalization (imageInResidueField ξ ρ A)) ∧ IsFractionField (imageInResidueField ξ ρ A) ∧ (imageInResidueField ξ ρ A).FG :=
  have hξA : ξ ∈ spec A := hv.chart_mem hX hAX hξX hAξ
  ⟨(hnf (imageInResidueField_fg hAξ hA.1) (isFractionField_imageInResidueField hb hker hsurj hAξ hξA)).1, isFractionField_imageInResidueField hb hker hsurj hAξ hξA, imageInResidueField_fg hAξ hA.1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField.isHomogeneous_imageInResidueField (hgr : GradingProperties Λ) {j : ℕ} {G : TorusGrading Λ L j} {G' : TorusGrading Λ M j}
    (heq : ∀ l (x : ξ), (x : L) ∈ G.pc l → ρ x ∈ G'.pc l) {A : Subalgebra Λ L} (hAξ : A ≤ ξ) (hAi : G.IsHomogeneous A) :
    G'.IsHomogeneous (imageInResidueField ξ ρ A) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, c, hc, hsum⟩ := hgr.decomp hAi (show (x : L) ∈ A from hx)
  have hx' : x = ∑ l ∈ s, (⟨c l, hAξ (hc l).2⟩ : ξ) := by
    ext; rw [hsum]; simp
  show ρ x ∈ _
  rw [hx', map_sum]
  refine Submodule.sum_mem _ (fun l _ => ?_)
  apply Submodule.mem_iSup_of_mem l
  exact Submodule.mem_inf.2 ⟨heq l _ (hc l).1, map_mem_imageInResidueField hAξ (hc l).2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField
