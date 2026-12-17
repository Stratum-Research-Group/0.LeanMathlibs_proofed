import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DominationNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LocalSubalgebraPreimage
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormalizationOfAffineChartMap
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
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {L K' M : Type u} [Field L] [Algebra Λ L] [FaithfulSMul Λ L]
  [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K'] [Field M] [Algebra Λ M] [FaithfulSMul Λ M]
  {V : PointSpace Λ L} {η ξ : Subalgebra Λ L} (h : ξ ≤ η) {ρ : η →ₐ[Λ] K'} {ρX : imageInResidueField η ρ ξ →ₐ[Λ] M}
  {X' : PointSpace Λ K'}

include h in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure.mem_normalizedClosure_of_mem_spec_normalization (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hNF : NormalizationFinite Λ) (hVv : IsNormalVariety V) (hξ : ξ ∈ V)
    (hρk : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) (hXs : Function.Surjective ρX)
    (hXk : ∀ x : imageInResidueField η ρ ξ, ρX x = 0 ↔ ¬ IsUnitIn (imageInResidueField η ρ ξ) (x : K'))
    (hX' : X' ⊆ {R' | ∃ R ∈ V, R ≤ η ∧ R' = imageInResidueField η ρ R}) {A' : Subalgebra Λ K'} (hA' : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A')
    (hA'X : spec A' ⊆ X') (hA'le : A' ≤ imageInResidueField η ρ ξ) {S : Subalgebra Λ M}
    (hS : S ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization ((A'.comap (imageInResidueField η ρ ξ).val).map ρX))) :
    S ∈ normalizedClosure V ξ (compositeResidueMap h ρ ρX) := by
  have hN' := isNormalAffineChart_normalization_map_of_spec_subset h hB hV hNF hVv hξ hρk hXs hXk hX' hA' hA'X hA'le
  obtain ⟨hSl, hSN⟩ := hB.spec_iff.1 hS
  have hSn : IsNormal S := (hB.pt ⟨_, hN', hS⟩).2.1
  have hSg : IsLocalSubalgebra (preimageIn (imageInResidueField η ρ ξ) ρX S) := isLocalSubalgebra_preimageIn hXk hSl
  have hA'S : A' ≤ preimageIn (imageInResidueField η ρ ξ) ρX S := fun y hy =>
    mem_preimageIn.2 ⟨⟨y, hA'le hy⟩, hSN.1 (le_normalization _ ⟨⟨y, hA'le hy⟩, hy, rfl⟩), rfl⟩
  obtain ⟨R'', ⟨hR'', hdom⟩, -⟩ := hB.centre hSg hA'S
  obtain ⟨R, hR, hRη, rfl⟩ := hX' (hA'X hR'')
  have hRS : imageInResidueField η ρ R ≤ preimageIn (imageInResidueField η ρ ξ) ρX S := hdom.1
  have hRP : imageInResidueField η ρ R ≤ imageInResidueField η ρ ξ := hRS.trans (comp_le _ _ _)
  have hA'R : A' ≤ imageInResidueField η ρ R := (hB.spec_iff.1 hR'').2.1
  have hξR : ξ ∈ spec R := mem_spec_of_imageInResidueField_le hB hV hVv h hρk hξ hR hRη (isLocalSubalgebra_of_map_eq_zero_iff ρX hXk) hRP
  have hRξ : R ≤ ξ := (hB.spec_iff.1 hξR).2.1
  obtain ⟨normalChart, hA0, hRA0, hA0V⟩ := hV.pt hVv hR
  have hlocR : IsLocalizationOf normalChart R := (hB.spec_iff.1 hRA0).2
  have hA0R : normalChart ≤ R := hlocR.1
  refine ⟨normalChart, hA0, hA0V, hA0R.trans hRξ, ?_⟩
  have hval : ∀ x (hx : x ∈ R), ρX ⟨ρ ⟨x, hRη hx⟩, hRP (mem_imageInResidueField.2 ⟨_, hx, rfl⟩)⟩ ∈ S := by
    intro x hx
    obtain ⟨y, hyS, hy⟩ := mem_preimageIn.1 (hRS (mem_imageInResidueField.2 ⟨⟨x, hRη hx⟩, hx, rfl⟩))
    have e : y = ⟨ρ ⟨x, hRη hx⟩, hRP (mem_imageInResidueField.2 ⟨_, hx, rfl⟩)⟩ := Subtype.ext hy
    rw [← e]
    exact hyS
  have hCS : (normalChart.comap ξ.val).map (compositeResidueMap h ρ ρX) ≤ S := by
    rintro _ ⟨x, hx, rfl⟩
    exact hval (x : L) (hA0R hx)
  have hunit : ∀ b (hb : b ∈ R), IsUnitIn R b →
      IsUnitIn S (ρX ⟨ρ ⟨b, hRη hb⟩, hRP (mem_imageInResidueField.2 ⟨_, hb, rfl⟩)⟩) := by
    intro b hb hU
    refine (isUnitIn_preimageIn_iff hXk (hval b hb)).1 ⟨hRS (mem_imageInResidueField.2 ⟨_, hb, rfl⟩), ?_, ?_⟩
    · intro h0
      exact ((hρk _).1 h0) (isUnitIn_of_le hRη hU)
    · have hbb : (⟨b, hRη hb⟩ : η) * ⟨b⁻¹, hRη hU.2.2⟩ = 1 :=
        Subtype.ext (by show b * b⁻¹ = 1; rw [mul_inv_cancel₀ hU.2.1])
      have h1 : ρ ⟨b, hRη hb⟩ * ρ ⟨b⁻¹, hRη hU.2.2⟩ = 1 := by rw [← map_mul, hbb, map_one]
      have e : ρ ⟨b⁻¹, hRη hU.2.2⟩ = (ρ ⟨b, hRη hb⟩)⁻¹ := eq_inv_of_mul_eq_one_right h1
      exact hRS (mem_imageInResidueField.2 ⟨_, hU.2.2, e⟩)
  have hfrac : ∀ c ∈ (A'.comap (imageInResidueField η ρ ξ).val).map ρX,
      ∃ e ∈ QuasiProjectiveNormalizedBlowup.unitsAtSubmonoid hB ((normalChart.comap ξ.val).map (compositeResidueMap h ρ ρX)) S,
        e * c ∈ (normalChart.comap ξ.val).map (compositeResidueMap h ρ ρX) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hzR, hz⟩ := mem_imageInResidueField.1 (hA'R hy)
    obtain ⟨a, ha, b, hb, hbU, hzab⟩ := hlocR.2 _ hzR
    refine ⟨ρX ⟨ρ ⟨b, hRη (hA0R hb)⟩, hRP (mem_imageInResidueField.2 ⟨_, hA0R hb, rfl⟩)⟩,
      ⟨⟨⟨b, hRξ (hA0R hb)⟩, hb, rfl⟩, hunit b (hA0R hb) hbU⟩, ⟨⟨a, hRξ (hA0R ha)⟩, ha, ?_⟩⟩
    show ρX ⟨ρ ⟨a, hRη (hA0R ha)⟩, hRP (mem_imageInResidueField.2 ⟨_, hA0R ha, rfl⟩)⟩ =
      ρX ⟨ρ ⟨b, hRη (hA0R hb)⟩, hRP (mem_imageInResidueField.2 ⟨_, hA0R hb, rfl⟩)⟩ * ρX y
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    show ρ ⟨a, _⟩ = ρ ⟨b, _⟩ * (y : K')
    have hz' : (y : K') = ρ z := hz.symm
    rw [hz', ← map_mul]
    congr 1
    apply Subtype.ext
    show a = b * (z : L)
    rw [hzab]
    field_simp [hbU.2.1]
  have hnorm := fun y (hy : y ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization ((A'.comap (imageInResidueField η ρ ξ).val).map ρX)) =>
    QuasiProjectiveNormalizedBlowup.exists_isUnitIn_mul_mem_normalization hB hfrac hy
  exact hB.spec_iff.2 ⟨hSl, QuasiProjectiveNormalizedBlowup.isLocalizationOf_normalization hB hCS hSn hSN hnorm⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure
