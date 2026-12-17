import Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.CoordinateQuotientCharts
import Desingularization.SemistableReduction.SeriesFamilies.NormalizationDomination
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine

universe u

section
variable {k K L : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem isOpenIn_self {E : Type u} [Field E] [Algebra k E] {W : _root_.Desingularization.LogRegularModels.Model k E} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) : _root_.Desingularization.LogRegularModels.IsOpenSubspace W W := by
  obtain ⟨⟨s, -, -, hs, hWeq⟩, -⟩ := hW
  refine ⟨subset_rfl, fun R hR => ?_⟩
  have hR' := hR
  rw [hWeq, Set.mem_iUnion₂] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  refine ⟨A, hs A hA, hRA, ?_⟩
  rw [hWeq]
  exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.LogRegularModels.spec A) hA

theorem isNormal_of_mem_isNormalVariety {E : Type u} [Field E] [Algebra k E] {W : _root_.Desingularization.LogRegularModels.Model k E} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W)
    {R : Subalgebra k E} (hR : R ∈ W) : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R := by
  exact Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupProperties.isNormal_of_mem_variety
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k)
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k) hW hR

variable (F : GradedExtension k K L) {Y : _root_.Desingularization.LogRegularModels.Model k K} (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K)

private theorem spanIn_subset_of_subset_self {E : Type u} [Field E] [Algebra k E] {R : Subalgebra k E} {S : Set E}
    (hS : S ⊆ R) : Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  intro x hx
  simp only [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact R.zero_mem
  | add _ _ _ _ h1 h2 => exact R.add_mem h1 h2
  | smul r y _ h =>
    have hry : r • y = (r : E) * y := rfl
    rw [hry]
    exact R.mul_mem r.2 h

private theorem le_of_mem_spec_self {E : Type u} [Field E] [Algebra k E] {A R : Subalgebra k E}
    (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem ideal_subset_of_isCoherentIdeal (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) {R : Subalgebra k K} (hR : R ∈ Y) : I R ⊆ R := by
  obtain ⟨A, hA, hRA, hAY⟩ :=
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).pt hY hR
  obtain ⟨S, -, hSA, -, hIeq⟩ := hI A hA hAY
  rw [hIeq R hRA]
  exact spanIn_subset_of_subset_self (fun x hx => le_of_mem_spec_self hRA (hSA hx))

theorem gradedCenter_subset (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) {R₀ : Subalgebra k L} (h : R₀ ∈ productWithProjectiveLine F.embedding F.gradingElement Y) :
    gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I) (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) R₀ ⊆ R₀ := by
  have hinv : F.gradingElement ∉ R₀ → F.gradingElement⁻¹ ∈ R₀ := by
    intro hz
    obtain ⟨_, _, _, h'⟩ := exists_liesOver_of_mem_productWithLine _ _ _ h
    exact h'.resolve_left hz
  intro f hf
  rcases hf with ⟨hz, hf⟩ | ⟨hz, hf⟩
  · refine spanIn_subset_of_subset_self ?_ hf
    rintro x ⟨a, -, R, hRY, hlies, g, hg, rfl⟩
    refine R₀.mul_mem ?_ ?_
    · have hgR : g ∈ R := by
        rcases eq_or_ne a 0 with ha | ha
        · rw [cobordismIdeals, if_pos ha] at hg
          exact ideal_subset_of_isCoherentIdeal I hY hI hRY hg
        · rw [cobordismIdeals, if_neg ha] at hg
          exact hg
      exact hlies.1 (Subalgebra.mem_map.mpr ⟨g, hgR, rfl⟩)
    · rw [one_mul, zpow_natCast]
      exact R₀.pow_mem hz _
  · refine spanIn_subset_of_subset_self ?_ hf
    rintro x ⟨a, -, R, hRY, hlies, g, hg, rfl⟩
    refine R₀.mul_mem (hlies.1 (Subalgebra.mem_map.mpr ⟨g, hg, rfl⟩)) ?_
    rw [neg_one_mul, zpow_neg, zpow_natCast, ← inv_pow]
    exact R₀.pow_mem (hinv hz) _

private theorem le_normalization_self {E : Type u} [Field E] [Algebra k E] (C : Subalgebra k E) :
    C ≤ Desingularization.LogRegularModels.normalization C := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral C x
  exact isIntegral_algebraMap (R := C) (x := (⟨x, hx⟩ : C))

theorem mem_productWithLine_of_inv_mem (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) {R : Subalgebra k L} (h : R ∈ blowupOfProduct F.embedding F.gradingElement Y I)
    (hzi : F.gradingElement⁻¹ ∈ R) : R ∈ productWithProjectiveLine F.embedding F.gradingElement Y := by
  obtain ⟨R₀, hR₀, j, hj, hj0, A, rfl, hRA, hle₀, hnon⟩ := h
  have hzne := parameter_ne_zero F
  obtain ⟨R₁, hR₁Y, hlies, -⟩ := exists_liesOver_of_mem_productWithLine _ _ _ hR₀
  have hJsub := gradedCenter_subset F I hY hI hR₀
  have hNR := le_of_mem_spec_self hRA
  have hdivR : ∀ f ∈ gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I)
      (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) R₀, f / j ∈ R :=
    fun f hf => hNR (le_normalization_self _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hjinvR : j⁻¹ ∈ R := by
    by_cases hz : F.gradingElement ∈ R₀
    · have hzJ : F.gradingElement ∈ gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I)
          (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) R₀ := by
        refine Or.inl ⟨hz, ProductWithProjectiveLine.subset_spanIn ⟨1, Set.mem_univ _, R₁, hR₁Y, hlies, 1, ?_, ?_⟩⟩
        · rw [cobordismIdeals, if_neg one_ne_zero]
          exact R₁.one_mem
        · simp
      have hm := R.mul_mem hzi (hdivR _ hzJ)
      rwa [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hzne, one_mul] at hm
    · have h1J : (1 : L) ∈ gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I)
          (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) R₀ := by
        refine Or.inr ⟨hz, ProductWithProjectiveLine.subset_spanIn ⟨0, Set.mem_univ _, R₁, hR₁Y, hlies, 1, R₁.one_mem, ?_⟩⟩
        simp
      simpa using hdivR _ h1J
  have hjR₀ : j ∈ R₀ := hJsub hj
  have unit_of : ∀ b ∈ R₀, b⁻¹ ∈ R → b⁻¹ ∈ R₀ := by
    intro b hb hbinv
    by_contra hno
    have hnu : b ∈ Desingularization.LogRegularModels.nonUnits R₀ :=
      show b ∈ R₀ ∧ ¬ Desingularization.LogRegularModels.IsUnitIn R₀ b from
        ⟨hb, fun hu => hno (show b ∈ R₀ ∧ b ≠ 0 ∧ b⁻¹ ∈ R₀ from hu).2.2⟩
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact hno (by simp)
    exact (show b ∈ R ∧ ¬ Desingularization.LogRegularModels.IsUnitIn R b from hnon hnu).2
      (show b ∈ R ∧ b ≠ 0 ∧ b⁻¹ ∈ R from ⟨hle₀ hb, hb0, hbinv⟩)
  have hjunit : j⁻¹ ∈ R₀ := unit_of j hjR₀ hjinvR
  have hCR₀ : Algebra.adjoin k ((R₀ : Set L) ∪ (fun f => f / j) '' gradedIdeal F.embedding F.gradingElement Y
      (cobordismIdeals I) (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) R₀) ≤ R₀ := by
    apply Algebra.adjoin_le
    apply Set.union_subset (fun x hx => hx)
    rintro _ ⟨f, hf, rfl⟩
    show f / j ∈ R₀
    rw [div_eq_mul_inv]
    exact R₀.mul_mem (hJsub hf) hjunit
  have hNR₀ := normalize_le_of_le_of_isNormal hCR₀ (isNormal_of_mem_isNormalVariety (isVariety_product F hY) hR₀)
  obtain ⟨p, -, hpiff, hReq, -⟩ :=
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).atPrime hNR hRA
  have hle : R ≤ R₀ := by
    rw [hReq]
    apply Algebra.adjoin_le
    apply Set.union_subset (fun x hx => hNR₀ hx)
    rintro x ⟨b, hb, rfl⟩
    have hbR₀ : (b : L) ∈ R₀ := hNR₀ b.2
    have hbu : Desingularization.LogRegularModels.IsUnitIn R (b : L) := by
      by_contra hno
      exact hb ((hpiff b).mpr hno)
    exact unit_of _ hbR₀ (show (b : L) ∈ R ∧ (b : L) ≠ 0 ∧ (b : L)⁻¹ ∈ R from hbu).2.2
  rw [le_antisymm hle hle₀]
  exact hR₀

end
end Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup
