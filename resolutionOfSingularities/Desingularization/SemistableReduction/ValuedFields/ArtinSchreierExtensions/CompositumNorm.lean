import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AmbientCompletion

noncomputable def absoluteValue {K : Type*} [Field K] (v : Valuation K ℝ≥0) : AbsoluteValue K ℝ where
  toFun x := (v x : ℝ)
  map_mul' x y := by simp
  nonneg' x := (v x).2
  eq_zero' x := by simp
  add_le' x y := by
    have h : (v (x + y) : ℝ) ≤ max (v x : ℝ) (v y) := by exact_mod_cast v.map_add x y
    exact h.trans (max_le_add_of_nonneg (v x).2 (v y).2)

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

abbrev BaseField := WithAbs (absoluteValue v)
abbrev CompletionField := UniformSpace.Completion (BaseField v)

theorem norm_base_field (x : BaseField v) : ‖x‖ = (v x.ofAbs : ℝ) := rfl

instance instIsUltrametricDistBaseField : IsUltrametricDist (BaseField v) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    rw [norm_base_field, norm_base_field, norm_base_field, WithAbs.ofAbs_add]; exact_mod_cast v.map_add _ _

instance instIsUltrametricDistCompletionField : IsUltrametricDist (CompletionField v) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
  refine UniformSpace.Completion.induction_on₂ x y ?_ fun a b => ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact IsUltrametricDist.norm_add_le_max a b

theorem norm_compositum (x : K) :
    ‖((WithAbs.toAbs (absoluteValue v) x : BaseField v) : CompletionField v)‖ = (v x : ℝ) := by
  rw [UniformSpace.Completion.norm_coe]; rfl

@[reducible] noncomputable def nnnorm (hv : ∃ x, v x ≠ 0 ∧ v x ≠ 1) : NontriviallyNormedField (CompletionField v) := by
  refine NontriviallyNormedField.ofNormNeOne ?_
  obtain ⟨x, h0, h1⟩ := hv
  refine ⟨((WithAbs.toAbs (absoluteValue v) x : BaseField v) : CompletionField v), norm_ne_zero_iff.1 ?_, ?_⟩
  · rw [norm_compositum]; exact_mod_cast h0
  · rw [norm_compositum]; exact_mod_cast h1

end

section
variable {F : Type u} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]

noncomputable def seminorm (x : AlgebraicClosure F) : ℝ≥0 :=
  ⟨spectralNorm F (AlgebraicClosure F) x, spectralNorm_nonneg _⟩

noncomputable def valuation : Valuation (AlgebraicClosure F) ℝ≥0 where
  toFun := seminorm
  map_zero' := NNReal.eq spectralNorm_zero
  map_one' := NNReal.eq spectralNorm_one
  map_mul' x y := NNReal.eq (spectralAlgNorm_mul x y)
  map_add_le_max' x y := by
    change seminorm (x + y) ≤ max (seminorm x) (seminorm y)
    rw [← NNReal.coe_le_coe, NNReal.coe_max]
    exact isNonarchimedean_spectralNorm x y

theorem valuation_of_algebraic (c : F) : (valuation (algebraMap F (AlgebraicClosure F) c) : ℝ) = ‖c‖ :=
  spectralNorm_extends c

end

theorem exists_extension {K : Type u} [Field K] (v : Valuation K ℝ≥0) (hv : ∃ x, v x ≠ 0 ∧ v x ≠ 1) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (w : Valuation Ω ℝ≥0) (ι : K →+* Ω),
      ∀ x, w (ι x) = v x := by
  let _ := nnnorm v hv
  refine ⟨AlgebraicClosure (CompletionField v), inferInstance, inferInstance, valuation,
    (algebraMap (CompletionField v) _).comp (UniformSpace.Completion.coeRingHom.comp
      (WithAbs.equiv (absoluteValue v)).symm.toRingHom), fun x => ?_⟩
  rw [← NNReal.coe_inj]
  exact (valuation_of_algebraic _).trans (norm_compositum v x)

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AmbientCompletion
