import Desingularization.WeakFactorization.CobordismEnds.GeneratorsAtInfinity
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.CobordismEnds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

section
variable {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}

theorem idealsAtZero_subset_idealsAtInfinity (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {R : Subalgebra k K} (hR : R ∈ Y) (a : ℕ) :
    J0 a R ⊆ Jinf b₀ R := by
  have h := idealsAtZero_le hH hR (le_max_left a a₀)
  rwa [hH.generates_at_zero (max a a₀) (le_max_right a a₀) R hR, hH.same_field R hR] at h

theorem weightedPower_eq_span_pow_of_top_weight (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {RY : Subalgebra k K} (hRY : RY ∈ Y) {y : K}
    (hy : y ∈ Jinf 0 RY) (hy0 : y ≠ 0) (hgen : ∀ b, ∀ x ∈ Jinf b RY, x / y ∈ RY) (m e : ℕ)
    (he : e = m * (a₀ + b₀ + 1) + m * (a₀ + b₀)) :
    coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) (m + m) e RY = _root_.Desingularization.LogRegularModels.spanIn RY {y ^ (m + m)} := by
  have hyInf : ∀ c, y ∈ Jinf c RY := fun c => idealsAtInfinity_le hH hRY (Nat.zero_le c) hy
  have hyZero : ∀ c, a₀ ≤ c → y ∈ J0 c RY := by
    intro c hc
    rw [hH.generates_at_zero c hc RY hRY, hH.same_field RY hRY]
    exact hyInf b₀
  simp only [coefficientPower, _root_.Desingularization.LogRegularModels.spanIn]
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨a, ha, hsum, g, hg, rfl⟩
    have hq : ∀ l, g l / y ∈ RY := fun l => hgen _ _ (hg l).2
    have hmem : (∏ l, g l / y) ∈ RY := Subalgebra.prod_mem RY (fun l _ => hq l)
    have hprod : (∏ l, g l) = (∏ l, g l / y) * y ^ (m + m) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        div_mul_cancel₀ _ (pow_ne_zero _ hy0)]
    rw [hprod]
    have hs := Submodule.smul_mem (Submodule.span RY {y ^ (m + m)}) (⟨_, hmem⟩ : RY)
      (Submodule.subset_span (Set.mem_singleton (y ^ (m + m))))
    simpa [Subalgebra.smul_def] using hs
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    apply Submodule.subset_span
    refine ⟨Fin.append (fun _ : Fin m => a₀ + b₀ + 1) (fun _ : Fin m => a₀ + b₀), ?_, ?_,
      fun _ => y, ?_, (Fin.prod_const (m + m) y).symm⟩
    · intro l
      refine Fin.addCases (fun i => ?_) (fun i => ?_) l
      · rw [Fin.append_left]
      · rw [Fin.append_right]; omega
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      rw [he]
    · intro l
      refine ⟨hyZero _ ?_, hyInf _⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) l
      · rw [Fin.append_left]; omega
      · rw [Fin.append_right]; omega

theorem quotient_eq_of_top_weight [Desingularization.PerfectBaseField k] (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) (d e : ℕ) (h2 : 2 ∣ d)
    (he : (e : ℚ) = (a₀ + b₀ + 1 - 1 / 2) * d) :
    weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e = Y := by
  obtain ⟨m, rfl⟩ := h2
  have he' : e = m * (a₀ + b₀ + 1) + m * (a₀ + b₀) := by
    have h' : (e : ℚ) = ((m * (a₀ + b₀ + 1) + m * (a₀ + b₀) : ℕ) : ℚ) := by
      rw [he]; push_cast; ring
    exact_mod_cast h'
  rw [weightedQuotient, two_mul]
  apply Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.normalizedBlowup_eq_self_of_isPrincipalAt
    variety_properties
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k)
    hH.is_variety
  · apply Desingularization.WeakFactorization.BirationalCobordism.Saturation.isCoherentIdeal_weightedPower
      subalgebraSpectrum_properties variety_properties idealSheaf_properties hH.is_variety
    · intro a
      exact Desingularization.WeakFactorization.BirationalCobordism.Saturation.isCoherentIdeal_inter
        subalgebraSpectrum_properties variety_properties idealSheaf_properties hH.is_variety
        (hH.ideal_at_zero a) (hH.ideal_at_infinity _)
    · rw [he']
      nlinarith [Nat.mul_le_mul_left m (Nat.le_succ (a₀ + b₀))]
  · intro R hR
    obtain ⟨y, hy, hy0, hgen⟩ := exists_generator_idealsAtInfinity hH hR
    exact ⟨y ^ (m + m), weightedPower_eq_span_pow_of_top_weight hH hR hy hy0 hgen m e he'⟩

end

end Desingularization.WeakFactorization.CobordismEnds
