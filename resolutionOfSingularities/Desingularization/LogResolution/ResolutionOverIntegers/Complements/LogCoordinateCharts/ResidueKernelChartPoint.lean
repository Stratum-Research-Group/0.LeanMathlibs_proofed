import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ResidueKernelNonUnits
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
universe u

section
variable {Λ : Type u} [CommRing Λ] {K K' L L₁ : Type u} [Field K] [Field K'] [Algebra Λ K] [Algebra Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] [Field L] [Field L₁] [Algebra Λ L] [Algebra Λ L₁] [Algebra L L₁]
  [IsScalarTower Λ L L₁] (η : Subalgebra Λ K) (T : K') (ρ : η →ₐ[Λ] L) (T₁ : L₁) (hT : Transcendental K T)

theorem isUnitIn_localizationAtResidueKernel_algebraMap {s : K} (h : IsUnitIn η s) : IsUnitIn (localizationAtResidueKernel η T ρ T₁ hT) (algebraMap K K' s) :=
  ⟨polynomialSubalgebra_le_localizationAtResidueKernel η T ρ T₁ hT (algebraMap_mem_polynomialSubalgebra η T ⟨s, h.1⟩), (_root_.map_ne_zero _).2 h.2.1, by
    rw [← map_inv₀]; exact polynomialSubalgebra_le_localizationAtResidueKernel η T ρ T₁ hT (algebraMap_mem_polynomialSubalgebra η T ⟨_, h.2.2⟩)⟩

theorem localizationAtResidueKernel_mem_spec_radiusTorsorChart (hB : ChartAxioms Λ) [FaithfulSMul Λ K] [FaithfulSMul Λ K'] [IsIntegrallyClosed η]
    (hfr : ∀ x : K, ∃ a ∈ η, ∃ b ∈ η, b ≠ 0 ∧ x = a / b) (hK' : IntermediateField.adjoin K {T} = ⊤)
    (hT₁ : Transcendental L T₁) {A : Subalgebra Λ K} (hAη : η ∈ spec A) (r : ℕ) (hr : 0 < r) :
    localizationAtResidueKernel η T ρ T₁ hT ∈ spec (radiusTorsorChart A 1 1 r T) := by
  obtain ⟨-, hAle, hAfr⟩ := hB.spec_iff.1 hAη
  have hu : algebraMap K K' (1 / 1) * T ^ r = T ^ r := by simp
  have hTx := isUnitIn_localizationAtResidueKernel_T η T ρ T₁ hT hT₁
  let B0 : Subalgebra Λ K' := Algebra.adjoin Λ (((mapToExtensionField (K' := K') A : Subalgebra Λ K') : Set K') ∪
    {algebraMap K K' (1 / 1) * T ^ r, (algebraMap K K' (1 / 1) * T ^ r)⁻¹})
  have hB0 : B0 ≤ localizationAtResidueKernel η T ρ T₁ hT := by
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · rintro _ ⟨a, ha, rfl⟩
      exact polynomialSubalgebra_le_localizationAtResidueKernel η T ρ T₁ hT (algebraMap_mem_polynomialSubalgebra η T ⟨a, hAle ha⟩)
    · rw [hu]
      refine Set.insert_subset_iff.2 ⟨pow_mem hTx.1 r, Set.singleton_subset_iff.2 ?_⟩
      rw [← inv_pow]; exact pow_mem hTx.2.2 r
  have hBc : radiusTorsorChart A 1 1 r T ≤ localizationAtResidueKernel η T ρ T₁ hT := by
    show Algebra.adjoin Λ {x | IsIntegral B0 x} ≤ _
    exact Algebra.adjoin_le fun x hx =>
      mem_localizationAtResidueKernel_of_isIntegral η T ρ T₁ hfr hT hK' x (isIntegral_of_le hB0 hx)
  have hB0Bc : B0 ≤ radiusTorsorChart A 1 1 r T := fun x hx =>
    Algebra.subset_adjoin (show IsIntegral B0 x from isIntegral_algebraMap (x := (⟨x, hx⟩ : B0)))
  have hTr : T ^ r ∈ B0 := by rw [← hu]; exact Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have hVarMemRadiusChart : T ∈ radiusTorsorChart A 1 1 r T :=
    Algebra.subset_adjoin (show IsIntegral B0 T from
      IsIntegral.of_pow hr (isIntegral_algebraMap (x := (⟨T ^ r, hTr⟩ : B0))))
  have hAB : ∀ a ∈ A, algebraMap K K' a ∈ radiusTorsorChart A 1 1 r T := fun a ha =>
    hB0Bc (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩))
  have clear : ∀ g : η[X], ∃ s ∈ A, IsUnitIn η s ∧ algebraMap K K' s * evalAtT η T g ∈ radiusTorsorChart A 1 1 r T := by
    intro g
    induction g using Polynomial.induction_on with
    | C c =>
      obtain ⟨a, ha, b, hb, hbu, e⟩ := hAfr c c.2
      refine ⟨b, hb, hbu, ?_⟩
      rw [evalAtT_C, ← map_mul, e, show b * (a / b) = a by field_simp [hbu.2.1]]
      exact hAB a ha
    | add p q hp hq =>
      obtain ⟨s, hs, hsu, h1⟩ := hp
      obtain ⟨t, ht, htu, h2⟩ := hq
      refine ⟨s * t, mul_mem hs ht, isUnitIn_mul hsu htu, ?_⟩
      convert add_mem (mul_mem (hAB t ht) h1) (mul_mem (hAB s hs) h2) using 1
      rw [map_add, map_mul]; ring
    | monomial n c h =>
      obtain ⟨s, hs, hsu, h1⟩ := h
      refine ⟨s, hs, hsu, ?_⟩
      convert mul_mem h1 hVarMemRadiusChart using 1
      rw [pow_succ, ← mul_assoc, map_mul, evalAtT_X]; ring
  refine hB.spec_iff.2 ⟨hB.loc_iff.2 (isLocalRing_localizationAtResidueKernel η T ρ T₁ hT), hBc, fun x hx => ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAtResidueKernel η T ρ T₁ hT).1 hx
  obtain ⟨s, hs, hsu, h1⟩ := clear a
  obtain ⟨t, ht, htu, h2⟩ := clear b
  refine ⟨_, mul_mem (hAB t ht) h1, _, mul_mem (hAB s hs) h2,
    isUnitIn_mul (isUnitIn_localizationAtResidueKernel_algebraMap η T ρ T₁ hT hsu) (isUnitIn_mul (isUnitIn_localizationAtResidueKernel_algebraMap η T ρ T₁ hT htu) (isUnitIn_localizationAtResidueKernel η T ρ T₁ hT hb)), ?_⟩
  have h0 := evalAtT_ne_zero_of_residueEvalAtT_ne_zero η T ρ T₁ hT hb
  have hs0 : algebraMap K K' s ≠ 0 := (_root_.map_ne_zero _).2 hsu.2.1
  have ht0 : algebraMap K K' t ≠ 0 := (_root_.map_ne_zero _).2 htu.2.1
  field_simp

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue
