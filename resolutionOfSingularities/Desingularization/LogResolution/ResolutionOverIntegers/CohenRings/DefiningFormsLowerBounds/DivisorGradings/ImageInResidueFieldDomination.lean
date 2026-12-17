import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.CompositeValuationSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {L L' : Type u} [Field L] [Algebra Λ L] [FaithfulSMul Λ L] [Field L'] [Algebra Λ L'] [FaithfulSMul Λ L']
  (η : Subalgebra Λ L) (ρ : η →ₐ[Λ] L')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.mem_nonUnitsIn_imageInResidueField (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) {R : Subalgebra Λ L} (hR : R ≤ η)
    (hL : IsLocalSubalgebra R) {x : η} (hx : (x : L) ∈ nonUnitsIn R) : ρ x ∈ nonUnitsIn (imageInResidueField η ρ R) := by
  refine ⟨residue_mem_imageInResidueField η ρ hx.1, fun hu => ?_⟩
  obtain ⟨y, hyR, hy⟩ := (mem_imageInResidueField_iff η ρ).1 hu.2.2
  have h0 : ρ (x * y - 1) = 0 := by
    rw [map_sub, map_mul, hy, map_one, mul_inv_cancel₀ hu.2.1, sub_self]
  have hnu := (hker _).1 h0
  have hxy : (x : L) * y ∈ R := mul_mem hx.1 hyR
  rcases hL _ hxy with h | h
  · exact hx.2 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.of_mul_left h hx.1 hyR)
  · apply hnu
    have := isUnitIn_neg (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mono hR h)
    simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.dominates_composite_of_dominates_imageInResidueField (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) {O : Subalgebra Λ L'} {R : Subalgebra Λ L}
    (hR : R ≤ η) (hL : IsLocalSubalgebra R) (hd : Dominates O (imageInResidueField η ρ R)) : Dominates (composite η ρ O) R := by
  refine ⟨fun r hr => (mem_composite η ρ).2 ⟨⟨r, hR hr⟩, hd.1 (residue_mem_imageInResidueField η ρ hr), rfl⟩, fun r hr => ?_⟩
  let x : η := ⟨r, hR hr.1⟩
  have h1 := hd.2 (mem_nonUnitsIn_imageInResidueField η ρ hker hR hL (x := x) hr)
  refine ⟨(mem_composite η ρ).2 ⟨x, h1.1, rfl⟩, fun hu => h1.2 ?_⟩
  obtain ⟨y, hyO, hy⟩ := (mem_composite η ρ).1 hu.2.2
  have hxy : x * y = 1 := Subtype.ext (by simp [x, hy, mul_inv_cancel₀ hu.2.1])
  have hρ : ρ x * ρ y = 1 := by rw [← map_mul, hxy, map_one]
  refine ⟨h1.1, left_ne_zero_of_mul_eq_one hρ, ?_⟩
  rw [← eq_inv_of_mul_eq_one_right hρ]; exact hyO
end

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {s : Fin e → Λ} {φ : Λ →+* Λ}
  {L L' : Type u} [Field L] [Algebra Λ L] [FaithfulSMul Λ L] [Field L'] [Algebra Λ L'] [FaithfulSMul Λ L']
  (η : Subalgebra Λ L) (ρ : η →ₐ[Λ] L')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.eq_of_dominates_imageInResidueField (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) {W : PointSpace Λ L} (hW : IsNormalVariety W)
    {R₁ R₂ : Subalgebra Λ L} (h₁ : R₁ ∈ W) (h₂ : R₂ ∈ W) (h₁η : R₁ ≤ η) (h₂η : R₂ ≤ η)
    {O : Subalgebra Λ L'} (hO : IsValuationSubalgebra O) (d₁ : Dominates O (imageInResidueField η ρ R₁))
    (d₂ : Dominates O (imageInResidueField η ρ R₂)) : R₁ = R₂ := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hFrobeniusLiftBase
  have l₁ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties.isLocalSubalgebra_of_mem hb hW h₁
  have l₂ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties.isLocalSubalgebra_of_mem hb hW h₂
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties.eq_of_dominates_common hb hW h₁ h₂ (isLocalSubalgebra_composite_of_isValuationSubalgebra η ρ hker hO)
    (dominates_composite_of_dominates_imageInResidueField η ρ hker h₁η l₁ d₁) (dominates_composite_of_dominates_imageInResidueField η ρ hker h₂η l₂ d₂)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety
