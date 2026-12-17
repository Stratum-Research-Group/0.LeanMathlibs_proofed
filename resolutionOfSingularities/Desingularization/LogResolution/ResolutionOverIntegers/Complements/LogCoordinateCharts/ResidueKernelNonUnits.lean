import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ResidueAlgHom
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
universe u

section
variable {Λ : Type u} [CommRing Λ] {K K' L L₁ : Type u} [Field K] [Field K'] [Algebra Λ K] [Algebra Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] [Field L] [Field L₁] [Algebra Λ L] [Algebra Λ L₁] [Algebra L L₁]
  [IsScalarTower Λ L L₁] (η : Subalgebra Λ K) (T : K') (ρ : η →ₐ[Λ] L) (T₁ : L₁) (hT : Transcendental K T)

theorem evalAtT_mem_spanIn_nonUnitsIn (a : η[X]) (ha : ∀ i, ρ (a.coeff i) = 0) (hρ : ∀ x, ρ x = 0 ↔ ¬ IsUnitIn η (x : K)) :
    evalAtT η T a ∈ spanIn (localizationAtResidueKernel η T ρ T₁ hT) ((algebraMap K K') '' nonUnitsIn η) := by
  rw [evalAtT, coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum_def]
  refine Submodule.sum_mem _ fun n _ => ?_
  have hTn : T ^ n ∈ localizationAtResidueKernel η T ρ T₁ hT := pow_mem (polynomialSubalgebra_le_localizationAtResidueKernel η T ρ T₁ hT (T_mem_polynomialSubalgebra η T)) n
  have hm : (algebraMap K K') ((a.coeff n : η) : K) ∈ (algebraMap K K') '' nonUnitsIn η :=
    ⟨_, ⟨(a.coeff n).2, (hρ _).1 (ha n)⟩, rfl⟩
  have := Submodule.smul_mem (Submodule.span (localizationAtResidueKernel η T ρ T₁ hT) ((algebraMap K K') '' nonUnitsIn η))
    (⟨T ^ n, hTn⟩ : localizationAtResidueKernel η T ρ T₁ hT) (Submodule.subset_span hm)
  rw [Subalgebra.smul_def] at this
  simpa [mul_comm] using this

theorem nonUnitsIn_localizationAtResidueKernel (hB : ChartAxioms Λ) [FaithfulSMul Λ K'] (hρ : ∀ x, ρ x = 0 ↔ ¬ IsUnitIn η (x : K))
    (hT₁ : Transcendental L T₁) :
    nonUnitsIn (localizationAtResidueKernel η T ρ T₁ hT) = spanIn (localizationAtResidueKernel η T ρ T₁ hT) ((algebraMap K K') '' nonUnitsIn η) := by
  apply le_antisymm
  · rintro x ⟨hx, hxu⟩
    obtain ⟨a, b, hb, ex⟩ := (mem_localizationAtResidueKernel η T ρ T₁ hT).1 hx
    have ha : residueEvalAtT η ρ T₁ a = 0 := by
      by_contra ha
      apply hxu
      refine ⟨hx, ?_, ?_⟩
      · rw [ex]; exact div_ne_zero (evalAtT_ne_zero_of_residueEvalAtT_ne_zero η T ρ T₁ hT ha) (evalAtT_ne_zero_of_residueEvalAtT_ne_zero η T ρ T₁ hT hb)
      · rw [ex, inv_div]; exact (mem_localizationAtResidueKernel η T ρ T₁ hT).2 ⟨b, a, ha, rfl⟩
    have hs := evalAtT_mem_spanIn_nonUnitsIn η T ρ T₁ hT a ((residueEvalAtT_eq_zero_iff η ρ T₁ hT₁ a).1 ha) hρ
    have hbi := (isUnitIn_localizationAtResidueKernel η T ρ T₁ hT hb).2.2
    have := Submodule.smul_mem _ (⟨_, hbi⟩ : localizationAtResidueKernel η T ρ T₁ hT) hs
    rw [Subalgebra.smul_def] at this
    rw [ex, div_eq_inv_mul]; exact this
  · have hloc : IsLocalSubalgebra (localizationAtResidueKernel η T ρ T₁ hT) := hB.loc_iff.2 (isLocalRing_localizationAtResidueKernel η T ρ T₁ hT)
    rw [← hB.nonU_add hloc]
    apply Submodule.span_mono
    rintro _ ⟨z, ⟨hz, hzu⟩, rfl⟩
    have e := evalAtT_C η T ⟨z, hz⟩
    refine ⟨?_, ?_⟩
    · rw [← e]; exact evalAtT_mem_localizationAtResidueKernel η T ρ T₁ hT _
    · rw [← e]; apply not_isUnitIn_localizationAtResidueKernel η T ρ T₁ hT; rw [residueEvalAtT_C, (hρ _).2 hzu, map_zero]

theorem comapBase_localizationAtResidueKernel (hρ : ∀ x, ρ x = 0 ↔ ¬ IsUnitIn η (x : K)) (hT₁ : Transcendental L T₁) :
    comapBase (K := K) (localizationAtResidueKernel η T ρ T₁ hT) = η := by
  ext z
  show algebraMap K K' z ∈ localizationAtResidueKernel η T ρ T₁ hT ↔ z ∈ η
  constructor
  · intro hz
    obtain ⟨a, b, hb, ex⟩ := (mem_localizationAtResidueKernel η T ρ T₁ hT).1 hz
    have hpb := evalAtT_ne_zero_of_residueEvalAtT_ne_zero η T ρ T₁ hT hb
    have e1 : evalAtT η T a = algebraMap K K' z * evalAtT η T b := by rw [ex, div_mul_cancel₀ _ hpb]
    rw [evalAtT_eq_aeval, evalAtT_eq_aeval] at e1
    have e2 : aeval T (a.map η.val.toRingHom) = aeval T (C z * b.map η.val.toRingHom) := by
      rw [map_mul, aeval_C, e1]
    have e3 := (transcendental_iff_injective.1 hT) e2
    obtain ⟨i, hi⟩ : ∃ i, ρ (b.coeff i) ≠ 0 := by
      by_contra h; push_neg at h; exact hb ((residueEvalAtT_eq_zero_iff η ρ T₁ hT₁ b).2 h)
    have hu : IsUnitIn η ((b.coeff i : η) : K) := by
      by_contra h; exact hi ((hρ _).2 h)
    have e4 := congrArg (fun p => p.coeff i) e3
    simp only [coeff_map, coeff_C_mul] at e4
    have : z = ((a.coeff i : η) : K) * ((b.coeff i : η) : K)⁻¹ := by
      have e5 : ((a.coeff i : η) : K) = z * ((b.coeff i : η) : K) := e4
      rw [e5, mul_assoc, mul_inv_cancel₀ hu.2.1, mul_one]
    rw [this]; exact mul_mem (a.coeff i).2 hu.2.2
  · intro hz
    rw [← evalAtT_C η T ⟨z, hz⟩]; exact evalAtT_mem_localizationAtResidueKernel η T ρ T₁ hT _

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue
