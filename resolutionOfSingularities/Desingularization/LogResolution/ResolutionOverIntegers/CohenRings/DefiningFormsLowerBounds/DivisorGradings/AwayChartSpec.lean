import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupSpaceNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueFieldDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SncLocusTorusStable
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.CompositeLocalSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalPullbackBoundaryIdeal end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalPullbackBoundaryIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalPullbackBoundaryIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {s : Fin e → Λ} {φ : Λ →+* Λ}
  {L L' : Type u} [Field L] [Algebra Λ L] [FaithfulSMul Λ L] [Field L'] [Algebra Λ L'] [FaithfulSMul Λ L']
  (η : Subalgebra Λ L) (ρ : η →ₐ[Λ] L')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.exists_mem_spec_imageInResidueField_eq (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) {A : Subalgebra Λ L} (hAη : A ≤ η)
    {R'' : Subalgebra Λ L'} (h : R'' ∈ spec (imageInResidueField η ρ A)) :
    ∃ R₂ ∈ spec A, R₂ ≤ η ∧ imageInResidueField η ρ R₂ = R'' := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hFrobeniusLiftBase
  obtain ⟨hL'', hLO⟩ := hb.spec_iff.1 h
  have hS := isLocalSubalgebra_composite η ρ hker hL''
  have hAS : A ≤ composite η ρ R'' := fun a ha =>
    (mem_composite η ρ).2 ⟨⟨a, hAη ha⟩, hLO.1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.residue_mem_imageInResidueField η ρ ha), rfl⟩
  obtain ⟨R₂, ⟨hR₂A, hdom⟩, -⟩ := hb.centre hS hAS
  have hR₂η : R₂ ≤ η := hdom.1.trans (composite_le η ρ R'')
  have hAR₂ : A ≤ R₂ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR₂A
  refine ⟨R₂, hR₂A, hR₂η, le_antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.mem_imageInResidueField_iff η ρ).1 hz
    exact apply_mem_of_mem_composite η ρ (hdom.1 hx)
  · intro z hz
    obtain ⟨a, ha, b, hb', hbu, rfl⟩ := hLO.2 z hz
    obtain ⟨a', ha', rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.mem_imageInResidueField_iff η ρ).1 ha
    obtain ⟨b', hb'A, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.mem_imageInResidueField_iff η ρ).1 hb'
    have hSu : IsUnitIn (composite η ρ R'') (b' : L) := isUnitIn_composite η ρ hker hbu
    have hR₂u : IsUnitIn R₂ (b' : L) := by
      by_contra hc
      exact (hdom.2 ⟨hAR₂ hb'A, hc⟩).2 hSu
    have hηu : IsUnitIn η (b' : L) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mono hR₂η hR₂u
    let y : η := ⟨(b' : L)⁻¹, hηu.2.2⟩
    have hy : ρ y = (ρ b')⁻¹ := apply_inv η ρ hηu
    have hm : ((a' * y : η) : L) ∈ R₂ := mul_mem (hAR₂ ha') hR₂u.2.2
    have hfin := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.residue_mem_imageInResidueField η ρ hm
    rwa [map_mul, hy, ← div_eq_mul_inv] at hfin
end

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {s : Fin e → Λ} {φ : Λ →+* Λ}
  {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.isUnitIn_pow {R : Subalgebra Λ K} {f : K} (h : IsUnitIn R f) (n : ℕ) : IsUnitIn R (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact ⟨one_mem R, one_ne_zero, by simp⟩
  | succ n ih => rw [pow_succ]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mul ih h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.mem_spec_and_isUnitIn_of_mem_spec_away (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) {B : Subalgebra Λ K} {f : K} (hf : f ∈ B) (h0 : f ≠ 0) {R : Subalgebra Λ K}
    (hR : R ∈ spec (away B f)) : R ∈ spec B ∧ IsUnitIn R f := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hFrobeniusLiftBase
  obtain ⟨hL, hLO⟩ := hb.spec_iff.1 hR
  have hBa : B ≤ away B f := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away B f
  have hfi : f⁻¹ ∈ away B f := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away B f
  have hu : IsUnitIn R f := ⟨hLO.1 (hBa hf), h0, hLO.1 hfi⟩
  refine ⟨hb.spec_iff.2 ⟨hL, hBa.trans hLO.1, fun x hx => ?_⟩, hu⟩
  obtain ⟨a, ha, c, hc, hcu, rfl⟩ := hLO.2 x hx
  obtain ⟨n, hn⟩ := (hb.mem_away hf h0).1 ha
  obtain ⟨m, hm⟩ := (hb.mem_away hf h0).1 hc
  refine ⟨f ^ m * (f ^ n * a), mul_mem (pow_mem hf m) hn, f ^ n * (f ^ m * c), mul_mem (pow_mem hf n) hm, ?_, ?_⟩
  · exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mul (isUnitIn_pow hu n) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mul (isUnitIn_pow hu m) hcu)
  · have hf0 : f ^ n ≠ 0 := pow_ne_zero _ h0
    have hf0' : f ^ m ≠ 0 := pow_ne_zero _ h0
    field_simp [hcu.2.1]
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization
