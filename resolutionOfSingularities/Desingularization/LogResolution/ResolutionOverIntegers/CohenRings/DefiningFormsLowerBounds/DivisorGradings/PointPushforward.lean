import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.SeminormPushforward
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
universe u

section
variable {Λ : Type u} [CommRing Λ] {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L']

variable (η : Subalgebra Λ L) (ρ : η →ₐ[Λ] L')

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward.mem_imageInResidueField {R : Subalgebra Λ L} {y : L'} : y ∈ imageInResidueField η ρ R ↔ ∃ a : η, (a : L) ∈ R ∧ ρ a = y := by
  simp only [imageInResidueField, Subalgebra.mem_map, Subalgebra.mem_comap, Subalgebra.coe_val]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward.imageInResidueField_mono {R R' : Subalgebra Λ L} (h : R ≤ R') : imageInResidueField η ρ R ≤ imageInResidueField η ρ R' := by
  intro y hy
  obtain ⟨a, ha, rfl⟩ := (mem_imageInResidueField η ρ).mp hy
  exact (mem_imageInResidueField η ρ).mpr ⟨a, h ha, rfl⟩

variable {η ρ}
variable (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L))
include hker

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward.isUnitIn_imageInResidueField_iff {R : Subalgebra Λ L} (hR : R ≤ η) (hloc : OneAddIsUnitOfNonUnit R) (a : η) (ha : (a : L) ∈ R) :
    IsUnitIn (imageInResidueField η ρ R) (ρ a) ↔ IsUnitIn R (a : L) := by
  constructor
  · rintro ⟨-, hne, hinv⟩
    obtain ⟨b, hb, hbe⟩ := (mem_imageInResidueField η ρ).mp hinv
    have hab : ρ (a * b - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hbe, mul_inv_cancel₀ hne, sub_self]
    have hnη := (hker _).mp hab
    have hnR : ((a * b - 1 : η) : L) ∈ R := by
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one]
      exact sub_mem (mul_mem ha hb) (one_mem _)
    have hnu : ¬ IsUnitIn R ((a * b - 1 : η) : L) := fun h => hnη (isUnitIn_of_le hR h)
    have hu := hloc _ hnR hnu
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one, add_sub_cancel] at hu
    obtain ⟨-, hne2, hinv2⟩ := hu
    refine ⟨ha, left_ne_zero_of_mul hne2, ?_⟩
    have : (a : L)⁻¹ = (b : L) * ((a : L) * (b : L))⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_comm (b : L), mul_assoc, mul_inv_cancel₀ (right_ne_zero_of_mul hne2), mul_one]
    rw [this]
    exact mul_mem hb hinv2
  · rintro ⟨-, hne, hinv⟩
    let b : η := ⟨(a : L)⁻¹, hR hinv⟩
    have hab : a * b = 1 := Subtype.ext (by simp [b, mul_inv_cancel₀ hne])
    have h1 : ρ a * ρ b = 1 := by rw [← map_mul, hab, map_one]
    refine ⟨(mem_imageInResidueField η ρ).mpr ⟨a, ha, rfl⟩, left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]
    exact (mem_imageInResidueField η ρ).mpr ⟨b, hinv, rfl⟩

end

section
variable {Λ : Type u} [CommRing Λ] {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L']
variable {η : Subalgebra Λ L} {ρ : η →ₐ[Λ] L'}

variable (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L))
include hker

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward.pushforward (w : LocalSeminorm Λ L) (hR : w.R ≤ η) : LocalSeminorm Λ L' where
  R := imageInResidueField η ρ w.R
  v := pushforwardValue w ρ
  junk := by
    intro x hx
    rw [pushforwardValue, dif_neg]
    exact fun h => hx ((mem_imageInResidueField η ρ).mpr h)
  nonneg := by
    intro x
    unfold pushforwardValue
    split_ifs
    · exact w.nonneg _
    · exact le_rfl
  one := by
    rw [← map_one ρ, pushforwardValue_eq hker w hR 1 (by simpa using one_mem w.R)]
    simpa using w.one
  mul := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := (mem_imageInResidueField η ρ).mp hx
    obtain ⟨b, hb, rfl⟩ := (mem_imageInResidueField η ρ).mp hy
    rw [← map_mul, pushforwardValue_eq hker w hR _ (by simpa using mul_mem ha hb), pushforwardValue_eq hker w hR a ha,
      pushforwardValue_eq hker w hR b hb]
    simpa using w.mul _ ha _ hb
  add := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := (mem_imageInResidueField η ρ).mp hx
    obtain ⟨b, hb, rfl⟩ := (mem_imageInResidueField η ρ).mp hy
    rw [← map_add, pushforwardValue_eq hker w hR _ (by simpa using add_mem ha hb), pushforwardValue_eq hker w hR a ha,
      pushforwardValue_eq hker w hR b hb]
    simpa using w.add _ ha _ hb
  triv := by
    intro c
    rw [← ρ.commutes c, pushforwardValue_eq hker w hR _ (by simpa using w.R.algebraMap_mem c)]
    simpa using w.triv c
  supp := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := (mem_imageInResidueField η ρ).mp hx
    rw [pushforwardValue_eq hker w hR a ha, isUnitIn_imageInResidueField_iff hker hR (oneAddIsUnitOfNonUnit_point w) a ha]
    exact w.supp _ ha

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward.pushforward_point (w : LocalSeminorm Λ L) (hR : w.R ≤ η) : (pushforward hker w hR).R = imageInResidueField η ρ w.R := rfl

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward.pushforward_toFun (w : LocalSeminorm Λ L) (hR : w.R ≤ η) (a : η) (ha : (a : L) ∈ w.R) :
    (pushforward hker w hR).v (ρ a) = w.v a := pushforwardValue_eq hker w hR a ha

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward.pushforward_isCentredAt (w : LocalSeminorm Λ L) (hR : w.R ≤ η) {x : Subalgebra Λ L} (hc : w.IsCentredAt x) :
    (pushforward hker w hR).IsCentredAt (imageInResidueField η ρ x) := by
  refine ⟨imageInResidueField_mono η ρ hc.1, ?_⟩
  intro y hy
  obtain ⟨a, ha, rfl⟩ := (mem_imageInResidueField η ρ).mp hy
  rw [pushforward_toFun hker w hR a (hc.1 ha), isUnitIn_imageInResidueField_iff hker (hc.1.trans hR) (oneAddIsUnitOfNonUnit_of_isCentredAt w hc) a ha]
  exact hc.2 a ha

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward
