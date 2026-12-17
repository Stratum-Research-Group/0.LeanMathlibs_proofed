import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PolynomialSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
universe u

section
variable {Λ : Type u} [CommRing Λ] {K K' L L₁ : Type u} [Field K] [Field K'] [Algebra Λ K] [Algebra Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] [Field L] [Field L₁] [Algebra Λ L] [Algebra Λ L₁] [Algebra L L₁]
  [IsScalarTower Λ L L₁] (η : Subalgebra Λ K) (T : K') (ρ : η →ₐ[Λ] L) (T₁ : L₁)

noncomputable def residueEvalAtT : η[X] →+* L₁ := eval₂RingHom ((algebraMap L L₁).comp ρ.toRingHom) T₁

theorem residueEvalAtT_eq_aeval (g : η[X]) : residueEvalAtT η ρ T₁ g = aeval T₁ (g.map ρ.toRingHom) := by
  rw [aeval_def, eval₂_map]; rfl

theorem residueEvalAtT_C (a : η) : residueEvalAtT η ρ T₁ (C a) = algebraMap L L₁ (ρ a) := by simp [residueEvalAtT]

theorem residueEvalAtT_X : residueEvalAtT η ρ T₁ X = T₁ := by simp [residueEvalAtT]

theorem residueEvalAtT_eq_zero_iff (hT₁ : Transcendental L T₁) (g : η[X]) :
    residueEvalAtT η ρ T₁ g = 0 ↔ ∀ i, ρ (g.coeff i) = 0 := by
  rw [residueEvalAtT_eq_aeval, ← map_zero (aeval (R := L) T₁), (transcendental_iff_injective.1 hT₁).eq_iff, Polynomial.ext_iff]
  simp [coeff_map]

noncomputable def polynomialEquivSubalgebra (hT : Transcendental K T) : η[X] ≃+* polynomialSubalgebra η T :=
  RingEquiv.ofBijective ((evalAtT η T).codRestrict (polynomialSubalgebra η T) (evalAtT_mem η T))
    ⟨fun a b h => evalAtT_injective η T hT (congrArg Subtype.val h), by rintro ⟨_, g, rfl⟩; exact ⟨g, rfl⟩⟩

theorem polynomialEquivSubalgebra_symm_evalAtT (hT : Transcendental K T) (g : η[X]) : (polynomialEquivSubalgebra η T hT).symm ⟨evalAtT η T g, evalAtT_mem η T g⟩ = g :=
  (RingEquiv.symm_apply_eq _).2 rfl

noncomputable def residueEvalOnPolynomialSubalgebra (hT : Transcendental K T) : polynomialSubalgebra η T →+* L₁ := (residueEvalAtT η ρ T₁).comp (polynomialEquivSubalgebra η T hT).symm.toRingHom

theorem residueEvalOnPolynomialSubalgebra_evalAtT (hT : Transcendental K T) (g : η[X]) : residueEvalOnPolynomialSubalgebra η T ρ T₁ hT ⟨evalAtT η T g, evalAtT_mem η T g⟩ = residueEvalAtT η ρ T₁ g := by
  simp only [residueEvalOnPolynomialSubalgebra, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, polynomialEquivSubalgebra_symm_evalAtT]

noncomputable def residueKernel (hT : Transcendental K T) : Ideal (polynomialSubalgebra η T) := RingHom.ker (residueEvalOnPolynomialSubalgebra η T ρ T₁ hT)

theorem residueKernel_isPrime (hT : Transcendental K T) : (residueKernel η T ρ T₁ hT).IsPrime := RingHom.ker_isPrime _

theorem mem_residueKernel (hT : Transcendental K T) (g : η[X]) :
    (⟨evalAtT η T g, evalAtT_mem η T g⟩ : polynomialSubalgebra η T) ∈ residueKernel η T ρ T₁ hT ↔ residueEvalAtT η ρ T₁ g = 0 := by
  rw [residueKernel, RingHom.mem_ker, residueEvalOnPolynomialSubalgebra_evalAtT]

noncomputable def localizationAtResidueKernel (hT : Transcendental K T) : Subalgebra Λ K' := localizationAt (polynomialSubalgebra η T) (residueKernel η T ρ T₁ hT)

theorem mem_localizationAtResidueKernel (hT : Transcendental K T) {x : K'} :
    x ∈ localizationAtResidueKernel η T ρ T₁ hT ↔ ∃ a b : η[X], residueEvalAtT η ρ T₁ b ≠ 0 ∧ x = evalAtT η T a / evalAtT η T b := by
  rw [localizationAtResidueKernel, mem_localizationAt_iff (residueKernel_isPrime η T ρ T₁ hT)]
  constructor
  · rintro ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩, hb, e⟩
    exact ⟨a, b, fun h => hb ((mem_residueKernel η T ρ T₁ hT b).2 h), e⟩
  · rintro ⟨a, b, hb, e⟩
    exact ⟨⟨_, evalAtT_mem η T a⟩, ⟨_, evalAtT_mem η T b⟩, fun h => hb ((mem_residueKernel η T ρ T₁ hT b).1 h), e⟩

theorem polynomialSubalgebra_le_localizationAtResidueKernel (hT : Transcendental K T) : polynomialSubalgebra η T ≤ localizationAtResidueKernel η T ρ T₁ hT := le_localizationAt _ _

theorem evalAtT_mem_localizationAtResidueKernel (hT : Transcendental K T) (g : η[X]) : evalAtT η T g ∈ localizationAtResidueKernel η T ρ T₁ hT :=
  polynomialSubalgebra_le_localizationAtResidueKernel η T ρ T₁ hT (evalAtT_mem η T g)

theorem isUnitIn_localizationAtResidueKernel (hT : Transcendental K T) {b : η[X]} (hb : residueEvalAtT η ρ T₁ b ≠ 0) :
    IsUnitIn (localizationAtResidueKernel η T ρ T₁ hT) (evalAtT η T b) :=
  isUnitIn_localizationAt (p := residueKernel η T ρ T₁ hT) (b := ⟨_, evalAtT_mem η T b⟩) (fun h => hb ((mem_residueKernel η T ρ T₁ hT b).1 h))

theorem not_isUnitIn_localizationAtResidueKernel (hT : Transcendental K T) {a : η[X]} (ha : residueEvalAtT η ρ T₁ a = 0) :
    ¬ IsUnitIn (localizationAtResidueKernel η T ρ T₁ hT) (evalAtT η T a) :=
  not_isUnitIn_localizationAt_of_mem (residueKernel_isPrime η T ρ T₁ hT) (a := ⟨_, evalAtT_mem η T a⟩) ((mem_residueKernel η T ρ T₁ hT a).2 ha)

theorem evalAtT_ne_zero_of_residueEvalAtT_ne_zero (hT : Transcendental K T) {b : η[X]} (hb : residueEvalAtT η ρ T₁ b ≠ 0) : evalAtT η T b ≠ 0 :=
  evalAtT_ne_zero η T hT (fun h => hb (by rw [h, map_zero]))

theorem isLocalRing_localizationAtResidueKernel (hT : Transcendental K T) : IsLocalRing (localizationAtResidueKernel η T ρ T₁ hT) :=
  isLocalRing_localizationAt (residueKernel_isPrime η T ρ T₁ hT)

theorem mem_localizationAtResidueKernel_of_isIntegral [IsIntegrallyClosed η] (hfr : ∀ x : K, ∃ a ∈ η, ∃ b ∈ η, b ≠ 0 ∧ x = a / b)
    (hT : Transcendental K T) (hK' : IntermediateField.adjoin K {T} = ⊤) (x : K')
    (hx : IsIntegral (localizationAtResidueKernel η T ρ T₁ hT) x) : x ∈ localizationAtResidueKernel η T ρ T₁ hT :=
  mem_localizationAt_of_isIntegral (residueKernel_isPrime η T ρ T₁ hT) (mem_polynomialSubalgebra_of_isIntegral η T hfr hT hK') x hx

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue
