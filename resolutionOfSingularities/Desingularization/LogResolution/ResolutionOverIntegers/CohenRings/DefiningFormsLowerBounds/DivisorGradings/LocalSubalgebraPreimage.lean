import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupQuasiProjective
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupFrame
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FinitenessOfNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.HomogeneousCoordinates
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
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {F F₂ : Type u} [Field F] [Algebra Λ F] [FaithfulSMul Λ F]
  [Field F₂] [Algebra Λ F₂] [FaithfulSMul Λ F₂]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure.preimageIn (P : Subalgebra Λ F) (φ : P →ₐ[Λ] F₂) (Q : Subalgebra Λ F₂) : Subalgebra Λ F := (Q.comap φ).map P.val

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure.mem_preimageIn {P : Subalgebra Λ F} {φ : P →ₐ[Λ] F₂} {Q : Subalgebra Λ F₂} {x : F} :
    x ∈ preimageIn P φ Q ↔ ∃ y : P, φ y ∈ Q ∧ (y : F) = x :=
  ⟨fun ⟨y, hy, e⟩ => ⟨y, hy, e⟩, fun ⟨y, hy, e⟩ => ⟨y, hy, e⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure.comp_le (P : Subalgebra Λ F) (φ : P →ₐ[Λ] F₂) (Q : Subalgebra Λ F₂) : preimageIn P φ Q ≤ P := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := mem_preimageIn.1 hx
  exact y.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure.mem_imageInResidueField {P R : Subalgebra Λ F} {φ : P →ₐ[Λ] F₂} {z : F₂} :
    z ∈ imageInResidueField P φ R ↔ ∃ y : P, (y : F) ∈ R ∧ φ y = z :=
  ⟨fun ⟨y, hy, e⟩ => ⟨y, hy, e⟩, fun ⟨y, hy, e⟩ => ⟨y, hy, e⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure.isUnitIn_of_le {R R' : Subalgebra Λ F} (h : R ≤ R') {x : F} (hx : IsUnitIn R x) : IsUnitIn R' x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure.isUnitIn_neg {R : Subalgebra Λ F} {x : F} : IsUnitIn R (-x) ↔ IsUnitIn R x := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by simpa using R.neg_mem h1, by simpa using h2, ?_⟩
    have := R.neg_mem h3
    rwa [inv_neg, neg_neg] at this
  · rintro ⟨h1, h2, h3⟩
    exact ⟨R.neg_mem h1, neg_ne_zero.2 h2, by rw [inv_neg]; exact R.neg_mem h3⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure.isUnitIn_preimageIn_iff {P : Subalgebra Λ F} {φ : P →ₐ[Λ] F₂} {Q : Subalgebra Λ F₂}
    (hker : ∀ y : P, φ y = 0 ↔ ¬ IsUnitIn P (y : F)) {y : P} (hy : φ y ∈ Q) :
    IsUnitIn (preimageIn P φ Q) (y : F) ↔ IsUnitIn Q (φ y) := by
  constructor
  · rintro ⟨-, hy0, hinv⟩
    obtain ⟨z, hzQ, hz⟩ := mem_preimageIn.1 hinv
    have hyz : y * z = 1 := Subtype.ext (by
      show (y : F) * (z : F) = 1
      rw [hz, mul_inv_cancel₀ hy0])
    have h1 : φ y * φ z = 1 := by rw [← map_mul, hyz, map_one]
    refine ⟨hy, left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right h1]
    exact hzQ
  · rintro ⟨-, h0, hinv⟩
    have hU : IsUnitIn P (y : F) := not_not.1 (fun h => h0 ((hker y).2 h))
    let z : P := ⟨(y : F)⁻¹, hU.2.2⟩
    have hyz : y * z = 1 := Subtype.ext (by
      show (y : F) * (y : F)⁻¹ = 1
      rw [mul_inv_cancel₀ hU.2.1])
    have h1 : φ y * φ z = 1 := by rw [← map_mul, hyz, map_one]
    have hz : φ z = (φ y)⁻¹ := eq_inv_of_mul_eq_one_right h1
    exact ⟨mem_preimageIn.2 ⟨y, hy, rfl⟩, hU.2.1, mem_preimageIn.2 ⟨z, hz ▸ hinv, rfl⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure.isLocalSubalgebra_preimageIn {P : Subalgebra Λ F} {φ : P →ₐ[Λ] F₂} {Q : Subalgebra Λ F₂}
    (hker : ∀ y : P, φ y = 0 ↔ ¬ IsUnitIn P (y : F)) (hQ : IsLocalSubalgebra Q) : IsLocalSubalgebra (preimageIn P φ Q) := by
  intro x hx
  obtain ⟨y, hyQ, rfl⟩ := mem_preimageIn.1 hx
  rcases hQ _ hyQ with h | h
  · exact Or.inl ((isUnitIn_preimageIn_iff hker hyQ).2 h)
  · have h1 : φ (1 - y) ∈ Q := by rw [map_sub, map_one]; exact h.1
    have h2 := (isUnitIn_preimageIn_iff hker h1).2 (by rw [map_sub, map_one]; exact h)
    right
    have e : ((1 - y : P) : F) = 1 - (y : F) := by push_cast; rfl
    rwa [e] at h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure.isLocalSubalgebra_of_map_eq_zero_iff {P : Subalgebra Λ F} (φ : P →ₐ[Λ] F₂)
    (hker : ∀ y : P, φ y = 0 ↔ ¬ IsUnitIn P (y : F)) : IsLocalSubalgebra P := by
  intro x hx
  by_cases h : φ ⟨x, hx⟩ = 0
  · right
    have h1 : φ (1 - ⟨x, hx⟩) ≠ 0 := by
      rw [map_sub, map_one, h, sub_zero]; exact one_ne_zero
    have h2 := not_not.1 (fun h' => h1 ((hker _).2 h'))
    have e : ((1 - ⟨x, hx⟩ : P) : F) = 1 - x := by push_cast; rfl
    rwa [e] at h2
  · exact Or.inl (not_not.1 (fun h' => h ((hker _).2 h')))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure.not_isUnitIn_imageInResidueField {P R : Subalgebra Λ F} {φ : P →ₐ[Λ] F₂}
    (hker : ∀ y : P, φ y = 0 ↔ ¬ IsUnitIn P (y : F)) (hRP : R ≤ P) (hR : IsLocalSubalgebra R) {x : F} (hx : x ∈ R)
    (hnx : ¬ IsUnitIn R x) : ¬ IsUnitIn (imageInResidueField P φ R) (φ ⟨x, hRP hx⟩) := by
  rintro ⟨-, h0, hinv⟩
  obtain ⟨z, hzR, hz⟩ := mem_imageInResidueField.1 hinv
  have h1 : φ (⟨x, hRP hx⟩ * z) = 1 := by rw [map_mul, hz, mul_inv_cancel₀ h0]
  have hw : φ (⟨x, hRP hx⟩ * z - 1) = 0 := by rw [map_sub, h1, map_one, sub_self]
  have hnw := (hker _).1 hw
  have hxzR : x * (z : F) ∈ R := R.mul_mem hx hzR
  rcases hR _ hxzR with hu | hu
  · apply hnx
    have hxz0 := hu.2.1
    have hx0 : x ≠ 0 := left_ne_zero_of_mul hxz0
    have hz0 : (z : F) ≠ 0 := right_ne_zero_of_mul hxz0
    refine ⟨hx, hx0, ?_⟩
    have e : x⁻¹ = (z : F) * (x * (z : F))⁻¹ := by field_simp
    rw [e]
    exact R.mul_mem hzR hu.2.2
  · apply hnw
    have e : ((⟨x, hRP hx⟩ * z - 1 : P) : F) = -(1 - x * (z : F)) := by push_cast; ring
    rw [e]
    exact isUnitIn_of_le hRP (isUnitIn_neg.2 hu)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure.dominates_comp {P R : Subalgebra Λ F} {φ : P →ₐ[Λ] F₂} {Q : Subalgebra Λ F₂}
    (hker : ∀ y : P, φ y = 0 ↔ ¬ IsUnitIn P (y : F)) (hRP : R ≤ P) (hR : IsLocalSubalgebra R) (hle : imageInResidueField P φ R ≤ Q)
    (hnon : nonUnitsIn (imageInResidueField P φ R) ⊆ nonUnitsIn Q) : Dominates (preimageIn P φ Q) R := by
  refine ⟨fun x hx => mem_preimageIn.2 ⟨⟨x, hRP hx⟩, hle (mem_imageInResidueField.2 ⟨_, hx, rfl⟩), rfl⟩, ?_⟩
  rintro x ⟨hx, hnx⟩
  have hyQ : φ ⟨x, hRP hx⟩ ∈ Q := hle (mem_imageInResidueField.2 ⟨_, hx, rfl⟩)
  refine ⟨mem_preimageIn.2 ⟨_, hyQ, rfl⟩, fun hU => ?_⟩
  have h2 := (isUnitIn_preimageIn_iff hker hyQ).1 hU
  exact (hnon ⟨mem_imageInResidueField.2 ⟨_, hx, rfl⟩, not_isUnitIn_imageInResidueField hker hRP hR hx hnx⟩).2 h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure.isFractionField_map_comap {P A : Subalgebra Λ F} {φ : P →ₐ[Λ] F₂} (hs : Function.Surjective φ)
    (hker : ∀ y : P, φ y = 0 ↔ ¬ IsUnitIn P (y : F)) (hA : IsLocalizationOf A P) : IsFractionField ((A.comap P.val).map φ) := by
  intro x
  obtain ⟨y, rfl⟩ := hs x
  obtain ⟨a, ha, b, hb, hbU, hy⟩ := hA.2 y y.2
  let a' : P := ⟨a, hA.1 ha⟩
  let b' : P := ⟨b, hA.1 hb⟩
  have hb0 : φ b' ≠ 0 := fun h => (hker b').1 h hbU
  refine ⟨φ a', ⟨a', ha, rfl⟩, φ b', ⟨b', hb, rfl⟩, hb0, ?_⟩
  rw [eq_div_iff hb0, ← map_mul]
  congr 1
  apply Subtype.ext
  show (y : F) * b = a
  rw [hy]
  field_simp [hbU.2.1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure.fg_map_comap {P A : Subalgebra Λ F} (φ : P →ₐ[Λ] F₂) (hA : A.FG) (hAP : A ≤ P) :
    ((A.comap P.val).map φ).FG := by
  apply Subalgebra.FG.map
  apply Subalgebra.fg_of_fg_map _ P.val Subtype.val_injective
  have e : (A.comap P.val).map P.val = A := by
    ext x
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ⟨⟨x, hAP hx⟩, hx, rfl⟩⟩
  rw [e]
  exact hA

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure
