import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ResidueKernelUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.RadiusTorsorLaurent
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorsorLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Polynomial Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
universe u

section
variable {Λ : Type u} [CommRing Λ] {K K' : Type u} [Field K] [Field K'] [Algebra Λ K] [Algebra Λ K']
  [Algebra K K'] [IsScalarTower Λ K K']

theorem isUnitIn_comapBase_of_isUnitIn_algebraMap {R' : Subalgebra Λ K'} {z : K} (h : IsUnitIn R' (algebraMap K K' z)) : IsUnitIn (comapBase (K := K) R') z :=
  ⟨h.1, fun e => h.2.1 (by rw [e, map_zero]), by
    show algebraMap K K' z⁻¹ ∈ R'
    rw [map_inv₀]; exact h.2.2⟩

theorem isLocalSubalgebra_comapBase {R' : Subalgebra Λ K'} (hl : IsLocalSubalgebra R') : IsLocalSubalgebra (comapBase (K := K) R') := by
  intro x hx
  rcases hl _ hx with h | h
  · exact Or.inl (isUnitIn_comapBase_of_isUnitIn_algebraMap h)
  · right
    apply isUnitIn_comapBase_of_isUnitIn_algebraMap
    rw [map_sub, map_one]
    exact h

theorem comapBase_eq_and_isLocalizationOf_laurent (hB : ChartAxioms Λ) [FaithfulSMul Λ K'] (η : Subalgebra Λ K) [IsIntegrallyClosed η]
    (hfr : ∀ x : K, ∃ a ∈ η, ∃ b ∈ η, b ≠ 0 ∧ x = a / b) (T : K') (hT : Transcendental K T)
    (hK' : IntermediateField.adjoin K {T} = ⊤)
    (ξ : Subalgebra Λ K') {A : Subalgebra Λ K} {m₁ m₂ : K} {r : ℕ}
    (hsp : ξ ∈ spec (radiusTorsorChart A m₁ m₂ r T)) (hηξ : ∀ z : η, algebraMap K K' z ∈ ξ) (hTu : IsUnitIn ξ T)
    (hAη : A ≤ η) (hc1 : m₂ / m₁ ∈ η) (hc2 : (m₂ / m₁)⁻¹ ∈ η)
    (hdom : ∀ z : η, ¬ IsUnitIn η (z : K) → ¬ IsUnitIn ξ (algebraMap K K' z)) :
    comapBase (K := K) ξ = η ∧
      IsLocalizationOf (Algebra.adjoin Λ (((mapToExtensionField (K' := K') η : Subalgebra Λ K') : Set K') ∪ {T, T⁻¹})) ξ := by
  obtain ⟨hlocξ, hBξ, hBfr⟩ := hB.spec_iff.1 hsp
  have hT0 : T ≠ 0 := hTu.2.1
  have hEn := mem_away_of_isIntegral hB (T_mem_polynomialSubalgebra η T) hT0 (mem_polynomialSubalgebra_of_isIntegral η T hfr hT hK')
  have hTiE : T⁻¹ ∈ away (polynomialSubalgebra η T) T := Algebra.subset_adjoin (Or.inr rfl)
  have hPE : polynomialSubalgebra η T ≤ away (polynomialSubalgebra η T) T := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  let B0 : Subalgebra Λ K' := Algebra.adjoin Λ (((mapToExtensionField (K' := K') A : Subalgebra Λ K') : Set K') ∪
    {algebraMap K K' (m₂ / m₁) * T ^ r, (algebraMap K K' (m₂ / m₁) * T ^ r)⁻¹})
  have hB0E : B0 ≤ away (polynomialSubalgebra η T) T := by
    refine Algebra.adjoin_le (Set.union_subset ?_ (Set.insert_subset_iff.2 ⟨?_, Set.singleton_subset_iff.2 ?_⟩))
    · rintro _ ⟨a, ha, rfl⟩
      exact hPE (algebraMap_mem_polynomialSubalgebra η T ⟨a, hAη ha⟩)
    · exact mul_mem (hPE (algebraMap_mem_polynomialSubalgebra η T ⟨_, hc1⟩)) (hPE (pow_mem (T_mem_polynomialSubalgebra η T) r))
    · rw [mul_inv, ← map_inv₀, ← inv_pow]
      exact mul_mem (hPE (algebraMap_mem_polynomialSubalgebra η T ⟨_, hc2⟩)) (pow_mem hTiE r)
  have hBE : radiusTorsorChart A m₁ m₂ r T ≤ away (polynomialSubalgebra η T) T := by
    show Algebra.adjoin Λ {x | IsIntegral B0 x} ≤ _
    exact Algebra.adjoin_le fun x hx => hEn x (isIntegral_of_le hB0E hx)
  have hEel : ∀ y ∈ away (polynomialSubalgebra η T) T, ∃ n : ℕ, ∃ g : η[X], y = evalAtT η T g / T ^ n := fun y hy => by
    obtain ⟨n, g, hg⟩ := (hB.mem_away (T_mem_polynomialSubalgebra η T) hT0).1 hy
    refine ⟨n, g, ?_⟩
    rw [hg]
    field_simp
  have hfrac : ∀ x ∈ ξ, ∃ a c : η[X], IsUnitIn ξ (evalAtT η T c) ∧ x = evalAtT η T a / evalAtT η T c := by
    intro x hx
    obtain ⟨b₁, hb₁, b₂, hb₂, hu₂, rfl⟩ := hBfr x hx
    obtain ⟨n, a, rfl⟩ := hEel b₁ (hBE hb₁)
    obtain ⟨m, c, rfl⟩ := hEel b₂ (hBE hb₂)
    have hc0 : evalAtT η T c ≠ 0 := (div_ne_zero_iff.1 hu₂.2.1).1
    refine ⟨a * X ^ m, c * X ^ n, ?_, ?_⟩
    · have : evalAtT η T (c * X ^ n) = (evalAtT η T c / T ^ m) * T ^ (m + n) := by
        rw [map_mul, map_pow, evalAtT_X, pow_add]
        field_simp
      rw [this]
      exact isUnitIn_mul hu₂ (isUnitIn_pow hTu _)
    · rw [map_mul, map_mul, map_pow, map_pow, evalAtT_X]
      field_simp
  have hnon : ∀ c : η[X], (∀ i, ¬ IsUnitIn η ((c.coeff i : η) : K)) → ¬ IsUnitIn ξ (evalAtT η T c) := by
    intro c hc hu
    have hs : evalAtT η T c ∈ spanIn ξ (nonUnitsIn ξ) := by
      rw [evalAtT, coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum_def]
      refine Submodule.sum_mem _ fun n _ => ?_
      have hm : (algebraMap K K') ((c.coeff n : η) : K) ∈ nonUnitsIn ξ := ⟨hηξ _, hdom _ (hc n)⟩
      have := Submodule.smul_mem (Submodule.span ξ (nonUnitsIn ξ)) (⟨T ^ n, pow_mem hTu.1 n⟩ : ξ)
        (Submodule.subset_span hm)
      rw [Subalgebra.smul_def] at this
      simpa [mul_comm] using this
    rw [hB.nonU_add hlocξ] at hs
    exact hs.2 hu
  refine ⟨?_, ?_⟩
  · ext z
    show algebraMap K K' z ∈ ξ ↔ z ∈ η
    constructor
    · intro hz
      obtain ⟨a, b, hbu, ex⟩ := hfrac _ hz
      have hpb := hbu.2.1
      have e1 : evalAtT η T a = algebraMap K K' z * evalAtT η T b := by rw [ex, div_mul_cancel₀ _ hpb]
      rw [evalAtT_eq_aeval, evalAtT_eq_aeval] at e1
      have e2 : aeval T (a.map η.val.toRingHom) = aeval T (C z * b.map η.val.toRingHom) := by
        rw [map_mul, aeval_C, e1]
      have e3 := (transcendental_iff_injective.1 hT) e2
      obtain ⟨i, hi⟩ : ∃ i, IsUnitIn η ((b.coeff i : η) : K) := by
        by_contra h
        push Not at h
        exact hnon b h hbu
      have e4 := congrArg (fun p => p.coeff i) e3
      simp only [coeff_map, coeff_C_mul] at e4
      have : z = ((a.coeff i : η) : K) * ((b.coeff i : η) : K)⁻¹ := by
        have e5 : ((a.coeff i : η) : K) = z * ((b.coeff i : η) : K) := e4
        rw [e5, mul_assoc, mul_inv_cancel₀ hi.2.1, mul_one]
      rw [this]
      exact mul_mem (a.coeff i).2 hi.2.2
    · intro hz
      exact hηξ ⟨z, hz⟩
  · set C := Algebra.adjoin Λ (((mapToExtensionField (K' := K') η : Subalgebra Λ K') : Set K') ∪ {T, T⁻¹}) with hC
    have hTC : T ∈ C := Algebra.subset_adjoin (Or.inr (Or.inl rfl))
    have hηC : ∀ z : η, algebraMap K K' z ∈ C := fun z =>
      Algebra.subset_adjoin (Or.inl ⟨z, z.2, rfl⟩)
    have hPC : polynomialSubalgebra η T ≤ C := polynomialSubalgebra_le η T hηC hTC
    refine ⟨?_, ?_⟩
    · refine Algebra.adjoin_le (Set.union_subset ?_ (Set.insert_subset_iff.2 ⟨hTu.1,
        Set.singleton_subset_iff.2 hTu.2.2⟩))
      rintro _ ⟨z, hz, rfl⟩
      exact hηξ ⟨z, hz⟩
    · intro x hx
      obtain ⟨a, c, hu, rfl⟩ := hfrac x hx
      exact ⟨_, hPC (evalAtT_mem η T a), _, hPC (evalAtT_mem η T c), hu, rfl⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorsorLocalization
