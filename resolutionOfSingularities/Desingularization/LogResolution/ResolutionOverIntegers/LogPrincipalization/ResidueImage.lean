import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ResidueSurjectivity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace ExistsClosedEmbeddingIntoAmbient

variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] {N : ℕ} {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
  (s : Fin (N + 1) → K)

noncomputable def residueImage (R : Subalgebra Λ (PolynomialFractionField Λ N)) : Subalgebra Λ K := (R.comap (localizationAtKernel s).val).map (residueAlgHom s)

theorem mem_residueImage {R : Subalgebra Λ (PolynomialFractionField Λ N)} {z : K} : z ∈ residueImage s R ↔ ∃ x ∈ R, x ∈ localizationAtKernel s ∧ residue s x = z := by
  simp only [residueImage, Subalgebra.mem_map, Subalgebra.mem_comap]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, y.2, rfl⟩
  · rintro ⟨x, hx, hxη, rfl⟩
    exact ⟨⟨x, hxη⟩, hx, rfl⟩

theorem isUnitIn_residueImage_iff {R : Subalgebra Λ (PolynomialFractionField Λ N)} (hRη : R ≤ localizationAtKernel s) (hloc : IsLocalSubalgebra R) {x : PolynomialFractionField Λ N} (hx : x ∈ R) :
    IsUnitIn R x ↔ IsUnitIn (residueImage s R) (residue s x) := by
  constructor
  · rintro ⟨-, h0, hi⟩
    have hne : residue s x ≠ 0 := (residue_ne_zero_iff s (hRη hx)).2 ⟨hRη hx, h0, hRη hi⟩
    obtain ⟨-, hr⟩ := residue_inv s (hRη hx) hne
    exact ⟨(mem_residueImage s).2 ⟨x, hx, hRη hx, rfl⟩, hne, (mem_residueImage s).2 ⟨x⁻¹, hi, hRη hi, hr⟩⟩
  · rintro ⟨-, hne, hi⟩
    obtain ⟨r, hr, hrη, hre⟩ := (mem_residueImage s).1 hi
    have hxr : residue s (x * r) = 1 := by rw [residue_mul s (hRη hx) hrη, hre, mul_inv_cancel₀ hne]
    rcases hloc (x * r) (R.mul_mem hx hr) with hu | hu
    · have hx0 : x ≠ 0 := fun h => hne (by rw [h, residue_zero])
      have hr0 : r ≠ 0 := right_ne_zero_of_mul hu.2.1
      refine ⟨hx, hx0, ?_⟩
      have : x⁻¹ = r * (x * r)⁻¹ := by field_simp
      rw [this]
      exact R.mul_mem hr hu.2.2
    · exfalso
      have h1 := (residue_ne_zero_iff s (hRη hu.1)).2 ⟨hRη hu.1, hu.2.1, hRη hu.2.2⟩
      rw [residue_sub s (Subalgebra.one_mem _) (hRη (R.mul_mem hx hr)), residue_one, hxr, sub_self] at h1
      exact h1 rfl

theorem residueImage_mem_spec (hB : ChartAxioms Λ) {A : Subalgebra Λ (PolynomialFractionField Λ N)} {B : Subalgebra Λ K} (h : MapsOntoByResidue (s := s) A B)
    {R : Subalgebra Λ (PolynomialFractionField Λ N)} (hR : R ∈ spec A) (hRη : R ≤ localizationAtKernel s) : residueImage s R ∈ spec B := by
  obtain ⟨hloc, hle, hfr⟩ := (hB.spec_iff).1 hR
  refine (hB.spec_iff).2 ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨x, hx, hxη, rfl⟩ := (mem_residueImage s).1 hz
    rcases hloc x hx with hu | hu
    · exact Or.inl ((isUnitIn_residueImage_iff s hRη hloc hx).1 hu)
    · right
      have := (isUnitIn_residueImage_iff s hRη hloc (R.sub_mem R.one_mem hx)).1 hu
      rwa [residue_sub s (Subalgebra.one_mem _) hxη, residue_one] at this
  · obtain ⟨x, hx, rfl⟩ := h.2.2 z hz
    exact (mem_residueImage s).2 ⟨x, hle hx, h.1 hx, rfl⟩
  · obtain ⟨x, hx, hxη, rfl⟩ := (mem_residueImage s).1 hz
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfr x hx
    have hbU' := (isUnitIn_residueImage_iff s hRη hloc (hle hb)).1 hbU
    exact ⟨residue s a, h.2.1 a ha, residue s b, h.2.1 b hb, hbU', (residue_div s (h.1 ha) (h.1 hb) hbU'.2.1).2⟩

theorem isUnitIn_one {L : Type u} [Field L] [Algebra Λ L] (R : Subalgebra Λ L) : IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by simp⟩

theorem isUnitIn_mul {L : Type u} [Field L] [Algebra Λ L] {R : Subalgebra Λ L} {x y : L} (hx : IsUnitIn R x)
    (hy : IsUnitIn R y) : IsUnitIn R (x * y) := by
  refine ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, ?_⟩
  rw [mul_inv]
  exact R.mul_mem hx.2.2 hy.2.2

noncomputable def liftPoint (A : Subalgebra Λ (PolynomialFractionField Λ N)) (R' : Subalgebra Λ K) (hA : A ≤ localizationAtKernel s) :
    Subalgebra Λ (PolynomialFractionField Λ N) where
  carrier := {x | ∃ a ∈ A, ∃ b ∈ A, IsUnitIn R' (residue s b) ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hbU, rfl⟩ ⟨c, hc, d, hd, hdU, rfl⟩
    refine ⟨a * c, A.mul_mem ha hc, b * d, A.mul_mem hb hd, ?_, by rw [div_mul_div_comm]⟩
    rw [residue_mul s (hA hb) (hA hd)]; exact isUnitIn_mul hbU hdU
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hbU, rfl⟩ ⟨c, hc, d, hd, hdU, rfl⟩
    have hb0 : b ≠ 0 := fun h => hbU.2.1 (by rw [h, residue_zero])
    have hd0 : d ≠ 0 := fun h => hdU.2.1 (by rw [h, residue_zero])
    refine ⟨a * d + c * b, A.add_mem (A.mul_mem ha hd) (A.mul_mem hc hb), b * d, A.mul_mem hb hd, ?_, ?_⟩
    · rw [residue_mul s (hA hb) (hA hd)]; exact isUnitIn_mul hbU hdU
    · field_simp
  algebraMap_mem' r := ⟨algebraMap Λ _ r, A.algebraMap_mem r, 1, A.one_mem, by rw [residue_one]; exact isUnitIn_one R',
    by rw [div_one]⟩

theorem exists_mem_spec_residueImage_eq (hB : ChartAxioms Λ) {A : Subalgebra Λ (PolynomialFractionField Λ N)} {B : Subalgebra Λ K} (h : MapsOntoByResidue (s := s) A B)
    {R' : Subalgebra Λ K} (hR' : R' ∈ spec B) :
    ∃ RY ∈ spec A, RY ≤ localizationAtKernel s ∧ residueImage s RY = R' := by
  obtain ⟨hloc, hle, hfr⟩ := (hB.spec_iff).1 hR'
  have hA := h.1
  set RY := liftPoint s A R' hA with hRY
  have hb0 : ∀ {b : PolynomialFractionField Λ N}, IsUnitIn R' (residue s b) → b ≠ 0 := fun hbU h => hbU.2.1 (by rw [h, residue_zero])
  have hAR : A ≤ RY := fun a ha => ⟨a, ha, 1, A.one_mem, by rw [residue_one]; exact isUnitIn_one R', by rw [div_one]⟩
  have hRYη : RY ≤ localizationAtKernel s := by
    rintro _ ⟨a, ha, b, hb, hbU, rfl⟩
    exact (residue_div s (hA ha) (hA hb) hbU.2.1).1
  have hrr : ∀ {a b}, a ∈ A → b ∈ A → IsUnitIn R' (residue s b) → residue s (a / b) = residue s a / residue s b :=
    fun ha hb hbU => (residue_div s (hA ha) (hA hb) hbU.2.1).2
  refine ⟨RY, (hB.spec_iff).2 ⟨?_, hAR, ?_⟩, hRYη, ?_⟩
  · rintro _ ⟨a, ha, b, hb, hbU, rfl⟩
    have hx : residue s a / residue s b ∈ R' := by
      rw [div_eq_mul_inv]
      exact R'.mul_mem (hle (h.2.1 a ha)) hbU.2.2
    rcases hloc _ hx with hu | hu
    · left
      have haU : IsUnitIn R' (residue s a) := by
        have := isUnitIn_mul hu hbU
        rwa [div_mul_cancel₀ _ hbU.2.1] at this
      refine ⟨⟨a, ha, b, hb, hbU, rfl⟩, div_ne_zero (hb0 haU) (hb0 hbU), ?_⟩
      rw [inv_div]
      exact ⟨b, hb, a, ha, haU, rfl⟩
    · right
      have hbaU : IsUnitIn R' (residue s (b - a)) := by
        rw [residue_sub s (hA hb) (hA ha)]
        have := isUnitIn_mul hbU hu
        rwa [mul_sub, mul_one, mul_div_cancel₀ _ hbU.2.1] at this
      have e : 1 - a / b = (b - a) / b := by field_simp [hb0 hbU]
      rw [e]
      refine ⟨⟨b - a, A.sub_mem hb ha, b, hb, hbU, rfl⟩, div_ne_zero (hb0 hbaU) (hb0 hbU), ?_⟩
      rw [inv_div]
      exact ⟨b, hb, b - a, A.sub_mem hb ha, hbaU, rfl⟩
  · rintro _ ⟨a, ha, b, hb, hbU, rfl⟩
    refine ⟨a, ha, b, hb, ⟨hAR hb, hb0 hbU, ?_⟩, rfl⟩
    rw [← one_div]
    exact ⟨1, A.one_mem, b, hb, hbU, rfl⟩
  · ext z
    rw [mem_residueImage]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, hbU, rfl⟩, -, rfl⟩
      rw [hrr ha hb hbU, div_eq_mul_inv]
      exact R'.mul_mem (hle (h.2.1 a ha)) hbU.2.2
    · intro hz
      obtain ⟨a', ha', b', hb', hbU', rfl⟩ := hfr z hz
      obtain ⟨a, ha, rfl⟩ := h.2.2 a' ha'
      obtain ⟨b, hb, rfl⟩ := h.2.2 b' hb'
      exact ⟨a / b, ⟨a, ha, b, hb, hbU', rfl⟩, hRYη ⟨a, ha, b, hb, hbU', rfl⟩, hrr ha hb hbU'⟩

end ExistsClosedEmbeddingIntoAmbient
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
