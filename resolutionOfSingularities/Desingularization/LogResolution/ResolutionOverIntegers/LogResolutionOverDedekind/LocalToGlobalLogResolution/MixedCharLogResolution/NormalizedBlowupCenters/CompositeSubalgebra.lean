import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DominationNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.NormalVarietyAxiomInstances
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CompositeSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
universe u

section
variable {Λ : Type u} [CommRing Λ] {F F₂ : Type u} [Field F] [Algebra Λ F] [Field F₂] [Algebra Λ F₂]

def compositeSubalgebra (P : Subalgebra Λ F) (φ : P →ₐ[Λ] F₂) (Q : Subalgebra Λ F₂) : Subalgebra Λ F := (Q.comap φ).map P.val

theorem mem_compositeSubalgebra {P : Subalgebra Λ F} {φ : P →ₐ[Λ] F₂} {Q : Subalgebra Λ F₂} {x : F} :
    x ∈ compositeSubalgebra P φ Q ↔ ∃ y : P, φ y ∈ Q ∧ (y : F) = x :=
  ⟨fun ⟨y, hy, e⟩ => ⟨y, hy, e⟩, fun ⟨y, hy, e⟩ => ⟨y, hy, e⟩⟩

theorem compositeSubalgebra_le (P : Subalgebra Λ F) (φ : P →ₐ[Λ] F₂) (Q : Subalgebra Λ F₂) : compositeSubalgebra P φ Q ≤ P := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := mem_compositeSubalgebra.1 hx
  exact y.2

theorem mem_imagePoint {P R : Subalgebra Λ F} {φ : P →ₐ[Λ] F₂} {z : F₂} :
    z ∈ imageInResidueField P φ R ↔ ∃ y : P, (y : F) ∈ R ∧ φ y = z :=
  ⟨fun ⟨y, hy, e⟩ => ⟨y, hy, e⟩, fun ⟨y, hy, e⟩ => ⟨y, hy, e⟩⟩

theorem isUnitIn_of_le {R R' : Subalgebra Λ F} (h : R ≤ R') {x : F} (hx : IsUnitIn R x) : IsUnitIn R' x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem isUnitIn_neg_iff {R : Subalgebra Λ F} {x : F} : IsUnitIn R (-x) ↔ IsUnitIn R x := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by simpa using R.neg_mem h1, by simpa using h2, ?_⟩
    have := R.neg_mem h3
    rwa [inv_neg, neg_neg] at this
  · rintro ⟨h1, h2, h3⟩
    exact ⟨R.neg_mem h1, neg_ne_zero.2 h2, by rw [inv_neg]; exact R.neg_mem h3⟩

theorem isUnitIn_compositeSubalgebra_iff {P : Subalgebra Λ F} {φ : P →ₐ[Λ] F₂} {Q : Subalgebra Λ F₂}
    (hker : ∀ y : P, φ y = 0 ↔ ¬ IsUnitIn P (y : F)) {y : P} (hy : φ y ∈ Q) :
    IsUnitIn (compositeSubalgebra P φ Q) (y : F) ↔ IsUnitIn Q (φ y) := by
  constructor
  · rintro ⟨-, hy0, hinv⟩
    obtain ⟨z, hzQ, hz⟩ := mem_compositeSubalgebra.1 hinv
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
    exact ⟨mem_compositeSubalgebra.2 ⟨y, hy, rfl⟩, hU.2.1, mem_compositeSubalgebra.2 ⟨z, hz ▸ hinv, rfl⟩⟩

theorem isLocalSubalgebra_compositeSubalgebra {P : Subalgebra Λ F} {φ : P →ₐ[Λ] F₂} {Q : Subalgebra Λ F₂}
    (hker : ∀ y : P, φ y = 0 ↔ ¬ IsUnitIn P (y : F)) (hQ : IsLocalSubalgebra Q) : IsLocalSubalgebra (compositeSubalgebra P φ Q) := by
  intro x hx
  obtain ⟨y, hyQ, rfl⟩ := mem_compositeSubalgebra.1 hx
  rcases hQ _ hyQ with h | h
  · exact Or.inl ((isUnitIn_compositeSubalgebra_iff hker hyQ).2 h)
  · have h1 : φ (1 - y) ∈ Q := by rw [map_sub, map_one]; exact h.1
    have h2 := (isUnitIn_compositeSubalgebra_iff hker h1).2 (by rw [map_sub, map_one]; exact h)
    right
    have e : ((1 - y : P) : F) = 1 - (y : F) := by push_cast; rfl
    rwa [e] at h2

theorem not_isUnitIn_imagePoint {P R : Subalgebra Λ F} {φ : P →ₐ[Λ] F₂}
    (hker : ∀ y : P, φ y = 0 ↔ ¬ IsUnitIn P (y : F)) (hRP : R ≤ P) (hR : IsLocalSubalgebra R) {x : F} (hx : x ∈ R)
    (hnx : ¬ IsUnitIn R x) : ¬ IsUnitIn (imageInResidueField P φ R) (φ ⟨x, hRP hx⟩) := by
  rintro ⟨-, h0, hinv⟩
  obtain ⟨z, hzR, hz⟩ := mem_imagePoint.1 hinv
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
    exact isUnitIn_of_le hRP (isUnitIn_neg_iff.2 hu)

theorem dominates_compositeSubalgebra {P R : Subalgebra Λ F} {φ : P →ₐ[Λ] F₂} {Q : Subalgebra Λ F₂}
    (hker : ∀ y : P, φ y = 0 ↔ ¬ IsUnitIn P (y : F)) (hRP : R ≤ P) (hR : IsLocalSubalgebra R) (hle : imageInResidueField P φ R ≤ Q)
    (hnon : nonUnitsIn (imageInResidueField P φ R) ⊆ nonUnitsIn Q) : Dominates (compositeSubalgebra P φ Q) R := by
  refine ⟨fun x hx => mem_compositeSubalgebra.2 ⟨⟨x, hRP hx⟩, hle (mem_imagePoint.2 ⟨_, hx, rfl⟩), rfl⟩, ?_⟩
  rintro x ⟨hx, hnx⟩
  have hyQ : φ ⟨x, hRP hx⟩ ∈ Q := hle (mem_imagePoint.2 ⟨_, hx, rfl⟩)
  refine ⟨mem_compositeSubalgebra.2 ⟨_, hyQ, rfl⟩, fun hU => ?_⟩
  have h2 := (isUnitIn_compositeSubalgebra_iff hker hyQ).1 hU
  exact (hnon ⟨mem_imagePoint.2 ⟨_, hx, rfl⟩, not_isUnitIn_imagePoint hker hRP hR hx hnx⟩).2 h2

theorem isFractionField_map_comap {P A : Subalgebra Λ F} {φ : P →ₐ[Λ] F₂} (hs : Function.Surjective φ)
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

theorem fg_map_comap {P A : Subalgebra Λ F} (φ : P →ₐ[Λ] F₂) (hA : A.FG) (hAP : A ≤ P) :
    ((A.comap P.val).map φ).FG := by
  apply Subalgebra.FG.map
  apply Subalgebra.fg_of_fg_map _ P.val Subtype.val_injective
  have e : (A.comap P.val).map P.val = A := by
    ext x
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ⟨⟨x, hAP hx⟩, hx, rfl⟩⟩
  rw [e]
  exact hA

theorem isLocalSubalgebra_of_mem (hB : SpecAxioms Λ) (hV : NormalVarietyAxioms Λ) {V : PointSpace Λ F} (hVv : IsNormalVariety V) {R : Subalgebra Λ F}
    (hR : R ∈ V) : IsLocalSubalgebra R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hVv hR
  exact (hB.pt ⟨A, hA, hRA⟩).1

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CompositeSubalgebra
