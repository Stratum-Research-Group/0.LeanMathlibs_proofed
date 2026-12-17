import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.CompleteValuedFields.DenseRangeAlgClosed
open scoped NNReal

universe u
namespace Desingularization.LogResolution.ThickLocalUniformization.ValuationTransport

noncomputable def absOfValuation {K : Type*} [Field K] (v : Valuation K ℝ≥0) : AbsoluteValue K ℝ where
  toFun x := (v x : ℝ)
  map_mul' x y := by simp
  nonneg' x := (v x).2
  eq_zero' x := by simp
  add_le' x y := by
    have h : (v (x + y) : ℝ) ≤ max (v x : ℝ) (v y) := by exact_mod_cast v.map_add x y
    exact h.trans (max_le_add_of_nonneg (v x).2 (v y).2)

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

abbrev WithValuationAbs := WithAbs (absOfValuation v)
abbrev ValuationCompletion := UniformSpace.Completion (WithValuationAbs v)

theorem norm_withValuationAbs (x : WithValuationAbs v) : ‖x‖ = (v x.ofAbs : ℝ) := rfl

instance instIsUltrametricDistWithValuationAbs : IsUltrametricDist (WithValuationAbs v) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    rw [norm_withValuationAbs, norm_withValuationAbs, norm_withValuationAbs, WithAbs.ofAbs_add]; exact_mod_cast v.map_add _ _

instance instIsUltrametricDistValuationCompletion : IsUltrametricDist (ValuationCompletion v) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
  refine UniformSpace.Completion.induction_on₂ x y ?_ fun a b => ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact IsUltrametricDist.norm_add_le_max a b

theorem norm_completion_toAbs (x : K) :
    ‖((WithAbs.toAbs (absOfValuation v) x : WithValuationAbs v) : ValuationCompletion v)‖ = (v x : ℝ) := by
  rw [UniformSpace.Completion.norm_coe]; rfl

@[reducible] noncomputable def nontriviallyNormedFieldCompletion (hv : ∃ x, v x ≠ 0 ∧ v x ≠ 1) : NontriviallyNormedField (ValuationCompletion v) := by
  refine NontriviallyNormedField.ofNormNeOne ?_
  obtain ⟨x, h0, h1⟩ := hv
  refine ⟨((WithAbs.toAbs (absOfValuation v) x : WithValuationAbs v) : ValuationCompletion v), norm_ne_zero_iff.1 ?_, ?_⟩
  · rw [norm_completion_toAbs]; exact_mod_cast h0
  · rw [norm_completion_toAbs]; exact_mod_cast h1

end

section
variable {F : Type u} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]

noncomputable def spectralNormNonnegReal (x : AlgebraicClosure F) : ℝ≥0 :=
  ⟨spectralNorm F (AlgebraicClosure F) x, spectralNorm_nonneg _⟩

noncomputable def spectralValuation : Valuation (AlgebraicClosure F) ℝ≥0 where
  toFun := spectralNormNonnegReal
  map_zero' := NNReal.eq spectralNorm_zero
  map_one' := NNReal.eq spectralNorm_one
  map_mul' x y := NNReal.eq (spectralAlgNorm_mul x y)
  map_add_le_max' x y := by
    change spectralNormNonnegReal (x + y) ≤ max (spectralNormNonnegReal x) (spectralNormNonnegReal y)
    rw [← NNReal.coe_le_coe, NNReal.coe_max]
    exact isNonarchimedean_spectralNorm x y

theorem spectralValuation_algebraMap (c : F) : (spectralValuation (algebraMap F (AlgebraicClosure F) c) : ℝ) = ‖c‖ :=
  spectralNorm_extends c

end

theorem exists_isAlgClosed_valuation_extension {K : Type u} [Field K] (v : Valuation K ℝ≥0) (hv : ∃ x, v x ≠ 0 ∧ v x ≠ 1) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (w : Valuation Ω ℝ≥0) (ι : K →+* Ω),
      ∀ x, w (ι x) = v x := by
  let _ := nontriviallyNormedFieldCompletion v hv
  refine ⟨AlgebraicClosure (ValuationCompletion v), inferInstance, inferInstance, spectralValuation,
    (algebraMap (ValuationCompletion v) _).comp (UniformSpace.Completion.coeRingHom.comp
      (WithAbs.equiv (absOfValuation v)).symm.toRingHom), fun x => ?_⟩
  rw [← NNReal.coe_inj]
  exact (spectralValuation_algebraMap _).trans (norm_completion_toAbs v x)

noncomputable def nnnormValuation (F : Type u) [NormedField F] [IsUltrametricDist F] : Valuation F ℝ≥0 where
  toFun x := ‖x‖₊
  map_zero' := nnnorm_zero
  map_one' := nnnorm_one
  map_mul' := nnnorm_mul
  map_add_le_max' x y := IsUltrametricDist.nnnorm_add_le_max x y

theorem isCompleteValuation_nnnormValuation (F : Type u) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] :
    IsCompleteValuation (nnnormValuation F) := by
  intro x hx
  have hc : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hx ⟨ε, hε.le⟩ (by exact_mod_cast hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    exact_mod_cast hN m hm n hn
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hy ε (by exact_mod_cast hε)
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  rw [dist_eq_norm] at this
  exact_mod_cast this

theorem isCompleteValuation_one (F : Type u) [Field F] [DecidableEq F] : IsCompleteValuation (1 : Valuation F ℝ≥0) := by
  intro x hx
  obtain ⟨N, hN⟩ := hx 1 one_pos
  refine ⟨x N, fun ε hε => ⟨N, fun n hn => ?_⟩⟩
  have h := hN n hn N le_rfl
  have h0 : x n - x N = 0 := by
    by_contra h0
    rw [Valuation.one_apply_of_ne_zero h0] at h
    exact lt_irrefl _ h
  rw [h0, map_zero]; exact hε

end Desingularization.LogResolution.ThickLocalUniformization.ValuationTransport

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.ThickLocalUniformization.ValuationTransport

theorem exists_isCompleteValuation_isAlgClosed_extension (p : ℕ) [Fact p.Prime] (H : Type u) [Field H] [CharP H p] (v : Valuation H ℝ≥0) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : CharP Ω p) (_ : IsAlgClosed Ω) (w : Valuation Ω ℝ≥0) (f : H →+* Ω),
      IsCompleteValuation w ∧ ∀ a : H, w (f a) = v a := by
  classical
  by_cases hv : ∃ x, v x ≠ 0 ∧ v x ≠ 1
  · obtain ⟨Ω₁, _, _, w₁, ι, hι⟩ := exists_isAlgClosed_valuation_extension v hv
    have hv₁ : ∃ x, w₁ x ≠ 0 ∧ w₁ x ≠ 1 := by
      obtain ⟨x, h0, h1⟩ := hv
      exact ⟨ι x, by rwa [hι], by rwa [hι]⟩
    let _ := nontriviallyNormedFieldCompletion w₁ hv₁
    let j : Ω₁ →+* ValuationCompletion w₁ := UniformSpace.Completion.coeRingHom.comp (WithAbs.equiv (absOfValuation w₁)).symm.toRingHom
    have hj : ∀ x, ‖j x‖ = (w₁ x : ℝ) := fun x => norm_completion_toAbs w₁ x
    have hc : CharP (ValuationCompletion w₁) p := charP_of_injective_ringHom (j.comp ι).injective p
    let _ : Algebra Ω₁ (ValuationCompletion w₁) := j.toAlgebra
    have hd : DenseRange (algebraMap Ω₁ (ValuationCompletion w₁)) :=
      UniformSpace.Completion.denseRange_coe.comp
        (WithAbs.equiv (absOfValuation w₁)).symm.surjective.denseRange (UniformSpace.Completion.continuous_coe _)
    have hac : IsAlgClosed (ValuationCompletion w₁) := Desingularization.NonarchimedeanAnalysis.LinearDisjointness.isAlgClosed_of_denseRange p hd
    refine ⟨ValuationCompletion w₁, inferInstance, hc, hac, nnnormValuation (ValuationCompletion w₁), j.comp ι, isCompleteValuation_nnnormValuation _, fun a => ?_⟩
    rw [← hι, ← NNReal.coe_inj]
    exact hj _
  · push_neg at hv
    refine ⟨AlgebraicClosure H, inferInstance, inferInstance, inferInstance, 1, algebraMap H _,
      isCompleteValuation_one _, fun a => ?_⟩
    by_cases ha : a = 0
    · simp [ha]
    · rw [Valuation.one_apply_of_ne_zero (by simpa using ha), hv a (by simpa using ha)]

end Desingularization.LogResolution.ThickLocalUniformization
