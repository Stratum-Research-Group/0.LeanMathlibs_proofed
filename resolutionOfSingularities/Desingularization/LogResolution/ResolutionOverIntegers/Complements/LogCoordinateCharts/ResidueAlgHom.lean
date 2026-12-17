import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ResidueKernelLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
universe u

theorem isUnitIn_mul {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {R : Subalgebra Λ K} {x y : K}
    (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

section
variable {Λ : Type u} [CommRing Λ] {K K' L L₁ : Type u} [Field K] [Field K'] [Algebra Λ K] [Algebra Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] [Field L] [Field L₁] [Algebra Λ L] [Algebra Λ L₁] [Algebra L L₁]
  [IsScalarTower Λ L L₁] (η : Subalgebra Λ K) (T : K') (ρ : η →ₐ[Λ] L) (T₁ : L₁) (hT : Transcendental K T)

noncomputable def residueFun (x : localizationAtResidueKernel η T ρ T₁ hT) : L₁ :=
  residueEvalAtT η ρ T₁ ((mem_localizationAtResidueKernel η T ρ T₁ hT).1 x.2).choose /
    residueEvalAtT η ρ T₁ ((mem_localizationAtResidueKernel η T ρ T₁ hT).1 x.2).choose_spec.choose

theorem residueFun_eq_div (x : localizationAtResidueKernel η T ρ T₁ hT) (a b : η[X]) (hb : residueEvalAtT η ρ T₁ b ≠ 0)
    (hx : (x : K') = evalAtT η T a / evalAtT η T b) : residueFun η T ρ T₁ hT x = residueEvalAtT η ρ T₁ a / residueEvalAtT η ρ T₁ b := by
  obtain ⟨hb', hx'⟩ := ((mem_localizationAtResidueKernel η T ρ T₁ hT).1 x.2).choose_spec.choose_spec
  rw [residueFun, div_eq_div_iff hb' hb, ← map_mul, ← map_mul]
  congr 1
  apply evalAtT_injective η T hT
  rw [map_mul, map_mul]
  have := hx'.symm.trans hx
  rwa [div_eq_div_iff (evalAtT_ne_zero_of_residueEvalAtT_ne_zero η T ρ T₁ hT hb') (evalAtT_ne_zero_of_residueEvalAtT_ne_zero η T ρ T₁ hT hb)] at this

theorem residueEvalAtT_one_ne_zero : residueEvalAtT η ρ T₁ 1 ≠ 0 := by rw [map_one]; exact one_ne_zero

noncomputable def residueAlgHom : localizationAtResidueKernel η T ρ T₁ hT →ₐ[Λ] L₁ where
  toFun := residueFun η T ρ T₁ hT
  map_one' := by
    rw [residueFun_eq_div η T ρ T₁ hT 1 1 1 (residueEvalAtT_one_ne_zero η ρ T₁) (by simp), div_self (residueEvalAtT_one_ne_zero η ρ T₁)]
  map_mul' x y := by
    obtain ⟨a, b, hb, ex⟩ := (mem_localizationAtResidueKernel η T ρ T₁ hT).1 x.2
    obtain ⟨c, d, hd, ey⟩ := (mem_localizationAtResidueKernel η T ρ T₁ hT).1 y.2
    have hbd : residueEvalAtT η ρ T₁ (b * d) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hd
    rw [residueFun_eq_div η T ρ T₁ hT x a b hb ex, residueFun_eq_div η T ρ T₁ hT y c d hd ey,
      residueFun_eq_div η T ρ T₁ hT (x * y) (a * c) (b * d) hbd (by
        rw [Subalgebra.coe_mul, ex, ey, map_mul, map_mul, div_mul_div_comm]), map_mul, map_mul, div_mul_div_comm]
  map_zero' := by
    rw [residueFun_eq_div η T ρ T₁ hT 0 0 1 (residueEvalAtT_one_ne_zero η ρ T₁) (by simp), map_zero, zero_div]
  map_add' x y := by
    obtain ⟨a, b, hb, ex⟩ := (mem_localizationAtResidueKernel η T ρ T₁ hT).1 x.2
    obtain ⟨c, d, hd, ey⟩ := (mem_localizationAtResidueKernel η T ρ T₁ hT).1 y.2
    have hbd : residueEvalAtT η ρ T₁ (b * d) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hd
    rw [residueFun_eq_div η T ρ T₁ hT x a b hb ex, residueFun_eq_div η T ρ T₁ hT y c d hd ey,
      residueFun_eq_div η T ρ T₁ hT (x + y) (a * d + b * c) (b * d) hbd (by
        rw [Subalgebra.coe_add, ex, ey, div_add_div _ _ (evalAtT_ne_zero_of_residueEvalAtT_ne_zero η T ρ T₁ hT hb) (evalAtT_ne_zero_of_residueEvalAtT_ne_zero η T ρ T₁ hT hd)]
        simp [map_add, map_mul]), div_add_div _ _ hb hd]
    simp [map_add, map_mul]
  commutes' c := by
    have e : ((algebraMap Λ (localizationAtResidueKernel η T ρ T₁ hT) c : localizationAtResidueKernel η T ρ T₁ hT) : K') =
        evalAtT η T (C (algebraMap Λ η c)) / evalAtT η T 1 := by
      rw [evalAtT_C, map_one, div_one, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap,
        ← IsScalarTower.algebraMap_apply]
    show residueFun η T ρ T₁ hT _ = _
    rw [residueFun_eq_div η T ρ T₁ hT _ _ 1 (residueEvalAtT_one_ne_zero η ρ T₁) e, map_one, div_one, residueEvalAtT_C, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply]

theorem residueAlgHom_eq_div (x : localizationAtResidueKernel η T ρ T₁ hT) (a b : η[X]) (hb : residueEvalAtT η ρ T₁ b ≠ 0)
    (hx : (x : K') = evalAtT η T a / evalAtT η T b) : residueAlgHom η T ρ T₁ hT x = residueEvalAtT η ρ T₁ a / residueEvalAtT η ρ T₁ b :=
  residueFun_eq_div η T ρ T₁ hT x a b hb hx

theorem residueAlgHom_eq_zero_iff (x : localizationAtResidueKernel η T ρ T₁ hT) : residueAlgHom η T ρ T₁ hT x = 0 ↔ ¬ IsUnitIn (localizationAtResidueKernel η T ρ T₁ hT) (x : K') := by
  obtain ⟨a, b, hb, ex⟩ := (mem_localizationAtResidueKernel η T ρ T₁ hT).1 x.2
  rw [residueAlgHom_eq_div η T ρ T₁ hT x a b hb ex, div_eq_zero_iff, or_iff_left hb]
  constructor
  · intro ha hu
    apply not_isUnitIn_localizationAtResidueKernel η T ρ T₁ hT ha
    have : evalAtT η T a = (x : K') * evalAtT η T b := by rw [ex, div_mul_cancel₀ _ (evalAtT_ne_zero_of_residueEvalAtT_ne_zero η T ρ T₁ hT hb)]
    rw [this]; exact isUnitIn_mul hu (isUnitIn_localizationAtResidueKernel η T ρ T₁ hT hb)
  · intro hu
    by_contra ha
    apply hu
    refine ⟨x.2, ?_, ?_⟩
    · rw [ex]; exact div_ne_zero (evalAtT_ne_zero_of_residueEvalAtT_ne_zero η T ρ T₁ hT ha) (evalAtT_ne_zero_of_residueEvalAtT_ne_zero η T ρ T₁ hT hb)
    · rw [ex, inv_div]; exact (mem_localizationAtResidueKernel η T ρ T₁ hT).2 ⟨b, a, ha, rfl⟩

theorem residueAlgHom_surjective (hs : Function.Surjective ρ)
    (hL : IntermediateField.adjoin L {T₁} = ⊤) : Function.Surjective (residueAlgHom η T ρ T₁ hT) := by
  intro y
  have hy : y ∈ IntermediateField.adjoin L {T₁} := by rw [hL]; exact IntermediateField.mem_top
  obtain ⟨r, s, e⟩ := (IntermediateField.mem_adjoin_simple_iff L y).1 hy
  obtain ⟨a, rfl⟩ := Polynomial.map_surjective ρ.toRingHom hs r
  obtain ⟨b, rfl⟩ := Polynomial.map_surjective ρ.toRingHom hs s
  rw [← residueEvalAtT_eq_aeval, ← residueEvalAtT_eq_aeval] at e
  by_cases hb : residueEvalAtT η ρ T₁ b = 0
  · exact ⟨0, by rw [map_zero, e, hb, div_zero]⟩
  · exact ⟨⟨_, (mem_localizationAtResidueKernel η T ρ T₁ hT).2 ⟨a, b, hb, rfl⟩⟩, by rw [e]; exact residueAlgHom_eq_div η T ρ T₁ hT _ a b hb rfl⟩

theorem residueAlgHom_algebraMap (z : η) (x : localizationAtResidueKernel η T ρ T₁ hT) (hx : (x : K') = algebraMap K K' z) :
    residueAlgHom η T ρ T₁ hT x = algebraMap L L₁ (ρ z) := by
  rw [residueAlgHom_eq_div η T ρ T₁ hT x (C z) 1 (residueEvalAtT_one_ne_zero η ρ T₁) (by rw [hx, evalAtT_C, map_one, div_one]), map_one,
    div_one, residueEvalAtT_C]

theorem residueAlgHom_T (x : localizationAtResidueKernel η T ρ T₁ hT) (hx : (x : K') = T) : residueAlgHom η T ρ T₁ hT x = T₁ := by
  rw [residueAlgHom_eq_div η T ρ T₁ hT x X 1 (residueEvalAtT_one_ne_zero η ρ T₁) (by rw [hx, evalAtT_X, map_one, div_one]), map_one,
    div_one, residueEvalAtT_X]

theorem ne_zero_of_transcendental (hT₁ : Transcendental L T₁) : T₁ ≠ 0 := fun h => hT₁ (h ▸ isAlgebraic_zero)

theorem isUnitIn_localizationAtResidueKernel_T (hT₁ : Transcendental L T₁) : IsUnitIn (localizationAtResidueKernel η T ρ T₁ hT) T := by
  have := isUnitIn_localizationAtResidueKernel η T ρ T₁ hT (b := X) (by rw [residueEvalAtT_X]; exact ne_zero_of_transcendental T₁ hT₁)
  rwa [evalAtT_X] at this

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue
