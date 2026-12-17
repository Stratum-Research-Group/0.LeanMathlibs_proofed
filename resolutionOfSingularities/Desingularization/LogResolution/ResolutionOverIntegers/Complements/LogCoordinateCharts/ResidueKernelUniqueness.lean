import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.IntegralAwayMembership
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Polynomial Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
universe u

theorem isUnitIn_one {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (S : Subalgebra Λ K) : IsUnitIn S 1 :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem isUnitIn_pow {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {S : Subalgebra Λ K} {x : K}
    (h : IsUnitIn S x) (n : ℕ) : IsUnitIn S (x ^ n) :=
  ⟨pow_mem h.1 n, pow_ne_zero _ h.2.1, by rw [← inv_pow]; exact pow_mem h.2.2 n⟩

section
variable {Λ : Type u} [CommRing Λ] {K K' L L₁ : Type u} [Field K] [Field K'] [Algebra Λ K] [Algebra Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] [Field L] [Field L₁] [Algebra Λ L] [Algebra Λ L₁] [Algebra L L₁]
  [IsScalarTower Λ L L₁] (η : Subalgebra Λ K) (T : K') (ρ : η →ₐ[Λ] L) (T₁ : L₁) (hT : Transcendental K T)

theorem eq_localizationAtResidueKernel (hB : ChartAxioms Λ) [FaithfulSMul Λ K'] [IsIntegrallyClosed η]
    (hfr : ∀ x : K, ∃ a ∈ η, ∃ b ∈ η, b ≠ 0 ∧ x = a / b) (hK' : IntermediateField.adjoin K {T} = ⊤)
    (hT₁ : Transcendental L T₁) (hρ : ∀ x, ρ x = 0 ↔ ¬ IsUnitIn η (x : K))
    (ξ : Subalgebra Λ K') {A : Subalgebra Λ K} {m₁ m₂ : K} {r : ℕ}
    (hsp : ξ ∈ spec (radiusTorsorChart A m₁ m₂ r T)) (hu : IsUnitIn ξ (algebraMap K K' (m₂ / m₁) * T ^ r))
    (hover : comapBase (K := K) ξ = η) (hTu : IsUnitIn ξ T)
    (hgen : nonUnitsIn ξ = spanIn ξ ((algebraMap K K') '' nonUnitsIn η)) : ξ = localizationAtResidueKernel η T ρ T₁ hT := by
  obtain ⟨-, hBξ, hBfr⟩ := hB.spec_iff.1 hsp
  have hdown : ∀ z : K, algebraMap K K' z ∈ ξ → z ∈ η := fun z hz => by
    have : z ∈ comapBase (K := K) ξ := hz
    rwa [hover] at this
  have hηξ : ∀ z : η, algebraMap K K' z ∈ ξ := fun z => by
    have : (z : K) ∈ comapBase (K := K) ξ := by rw [hover]; exact z.2
    exact this
  have hPξ : polynomialSubalgebra η T ≤ ξ := polynomialSubalgebra_le η T hηξ hTu.1
  have hT0 : T ≠ 0 := hTu.2.1
  have hEn := mem_away_of_isIntegral hB (T_mem_polynomialSubalgebra η T) hT0 (mem_polynomialSubalgebra_of_isIntegral η T hfr hT hK')
  have hTiE : T⁻¹ ∈ away (polynomialSubalgebra η T) T := Algebra.subset_adjoin (Or.inr rfl)
  have hPE : polynomialSubalgebra η T ≤ away (polynomialSubalgebra η T) T := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  let B0 : Subalgebra Λ K' := Algebra.adjoin Λ (((mapToExtensionField (K' := K') A : Subalgebra Λ K') : Set K') ∪
    {algebraMap K K' (m₂ / m₁) * T ^ r, (algebraMap K K' (m₂ / m₁) * T ^ r)⁻¹})
  have hB0B : B0 ≤ radiusTorsorChart A m₁ m₂ r T := fun x hx =>
    Algebra.subset_adjoin (show IsIntegral B0 x from isIntegral_algebraMap (x := (⟨x, hx⟩ : B0)))
  have hB0ξ : B0 ≤ ξ := hB0B.trans hBξ
  have hAη : ∀ a ∈ A, a ∈ η := fun a ha => hdown a (hB0ξ (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)))
  have hc1 : m₂ / m₁ ∈ η := hdown _ (by
    have : algebraMap K K' (m₂ / m₁) = (algebraMap K K' (m₂ / m₁) * T ^ r) * (T⁻¹) ^ r := by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hT0, one_pow, mul_one]
    rw [this]; exact mul_mem hu.1 (pow_mem hTu.2.2 r))
  have hc2 : (m₂ / m₁)⁻¹ ∈ η := hdown _ (by
    have : algebraMap K K' (m₂ / m₁)⁻¹ = (algebraMap K K' (m₂ / m₁) * T ^ r)⁻¹ * T ^ r := by
      rw [map_inv₀, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hT0), mul_one]
    rw [this]; exact mul_mem hu.2.2 (pow_mem hTu.1 r))
  have hB0E : B0 ≤ away (polynomialSubalgebra η T) T := by
    refine Algebra.adjoin_le (Set.union_subset ?_ (Set.insert_subset_iff.2 ⟨?_, Set.singleton_subset_iff.2 ?_⟩))
    · rintro _ ⟨a, ha, rfl⟩; exact hPE (algebraMap_mem_polynomialSubalgebra η T ⟨a, hAη a ha⟩)
    · exact mul_mem (hPE (algebraMap_mem_polynomialSubalgebra η T ⟨_, hc1⟩)) (hPE (pow_mem (T_mem_polynomialSubalgebra η T) r))
    · rw [mul_inv, ← map_inv₀, ← inv_pow]
      exact mul_mem (hPE (algebraMap_mem_polynomialSubalgebra η T ⟨_, hc2⟩)) (pow_mem hTiE r)
  have hBE : radiusTorsorChart A m₁ m₂ r T ≤ away (polynomialSubalgebra η T) T := by
    show Algebra.adjoin Λ {x | IsIntegral B0 x} ≤ _
    exact Algebra.adjoin_le fun x hx => hEn x (isIntegral_of_le hB0E hx)
  have hEel : ∀ y ∈ away (polynomialSubalgebra η T) T, ∃ n : ℕ, ∃ g : η[X], y = evalAtT η T g / T ^ n := fun y hy => by
    obtain ⟨n, g, hg⟩ := (hB.mem_away (T_mem_polynomialSubalgebra η T) hT0).1 hy
    refine ⟨n, g, ?_⟩
    rw [hg]; field_simp
  have hfrac : ∀ x ∈ ξ, ∃ a c : η[X], IsUnitIn ξ (evalAtT η T c) ∧ x = evalAtT η T a / evalAtT η T c := by
    intro x hx
    obtain ⟨b₁, hb₁, b₂, hb₂, hu₂, rfl⟩ := hBfr x hx
    obtain ⟨n, a, rfl⟩ := hEel b₁ (hBE hb₁)
    obtain ⟨m, c, rfl⟩ := hEel b₂ (hBE hb₂)
    have hc0 : evalAtT η T c ≠ 0 := (div_ne_zero_iff.1 hu₂.2.1).1
    refine ⟨a * X ^ m, c * X ^ n, ?_, ?_⟩
    · have : evalAtT η T (c * X ^ n) = (evalAtT η T c / T ^ m) * T ^ (m + n) := by
        rw [map_mul, map_pow, evalAtT_X, pow_add]; field_simp
      rw [this]; exact isUnitIn_mul hu₂ (isUnitIn_pow hTu _)
    · rw [map_mul, map_mul, map_pow, map_pow, evalAtT_X]; field_simp
  have hJ : ∀ y ∈ spanIn ξ ((algebraMap K K') '' nonUnitsIn η), ∃ c e : η[X], IsUnitIn ξ (evalAtT η T c) ∧
      residueEvalAtT η ρ T₁ e = 0 ∧ evalAtT η T c * y = evalAtT η T e := by
    intro y hy
    have hy' : y ∈ Submodule.span ξ ((algebraMap K K') '' nonUnitsIn η) := hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem y0 hy0 =>
      obtain ⟨z, ⟨hz, hzu⟩, rfl⟩ := hy0
      exact ⟨1, C ⟨z, hz⟩, by rw [map_one]; exact isUnitIn_one ξ,
        by rw [residueEvalAtT_C, (hρ ⟨z, hz⟩).2 hzu, map_zero], by rw [map_one, one_mul, evalAtT_C]⟩
    | zero => exact ⟨1, 0, by rw [map_one]; exact isUnitIn_one ξ, map_zero _, by rw [mul_zero, map_zero]⟩
    | add y₁ y₂ _ _ h₁ h₂ =>
      obtain ⟨c₁, e₁, hu₁, he₁, q₁⟩ := h₁
      obtain ⟨c₂, e₂, hu₂, he₂, q₂⟩ := h₂
      refine ⟨c₁ * c₂, c₂ * e₁ + c₁ * e₂, by rw [map_mul]; exact isUnitIn_mul hu₁ hu₂,
        by rw [map_add, map_mul, map_mul, he₁, he₂]; ring, ?_⟩
      rw [map_add, map_mul, map_mul, map_mul, ← q₁, ← q₂]; ring
    | smul s y _ h =>
      obtain ⟨c, e, hu, he, q⟩ := h
      obtain ⟨a, c', hu', hs⟩ := hfrac s s.2
      refine ⟨c' * c, a * e, by rw [map_mul]; exact isUnitIn_mul hu' hu, by rw [map_mul, he, mul_zero], ?_⟩
      have hc' := hu'.2.1
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_mul, ← q, hs]
      field_simp
  have h1 : ∀ g : η[X], residueEvalAtT η ρ T₁ g = 0 → ¬ IsUnitIn ξ (evalAtT η T g) := fun g hg hu => by
    have hs := evalAtT_mem_spanIn_image_nonUnitsIn η T ρ ξ hTu.1 g ((residueEvalAtT_eq_zero_iff η ρ T₁ hT₁ g).1 hg) hρ
    rw [← hgen] at hs
    exact hs.2 hu
  have hkey : ∀ g : η[X], IsUnitIn ξ (evalAtT η T g) ↔ residueEvalAtT η ρ T₁ g ≠ 0 := by
    intro g
    constructor
    · intro hu hg; exact h1 g hg hu
    · intro hg
      by_contra hn
      have hs : evalAtT η T g ∈ spanIn ξ ((algebraMap K K') '' nonUnitsIn η) := by
        rw [← hgen]; exact ⟨hPξ (evalAtT_mem η T g), hn⟩
      obtain ⟨c, e, hu, he, q⟩ := hJ _ hs
      rw [← map_mul] at q
      have := evalAtT_injective η T hT q
      rw [← this, map_mul] at he
      exact h1 c ((mul_eq_zero.1 he).resolve_right hg) hu
  ext x
  constructor
  · intro hx
    obtain ⟨a, c, hu, rfl⟩ := hfrac x hx
    exact (mem_localizationAtResidueKernel η T ρ T₁ hT).2 ⟨a, c, (hkey c).1 hu, rfl⟩
  · intro hx
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAtResidueKernel η T ρ T₁ hT).1 hx
    rw [div_eq_mul_inv]
    exact mul_mem (hPξ (evalAtT_mem η T a)) ((hkey b).2 hb).2.2

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue
