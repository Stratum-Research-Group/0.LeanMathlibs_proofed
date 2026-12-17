import Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolutionOfModel
import Desingularization.LogResolution.RegularSystemMonomials.SpecializationFactors
import Desingularization.LogResolution.RegularSystemMonomials.RegularTransverseCuts.RegularTransverseCuts
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.SingularLocusIdeals
universe u

theorem regularOfTransverseCut_of_perfect (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.LogResolution.RegularSystemMonomials.RegularOfTransverseCut k := by
  exact RegularTransverseCuts.regularOfTransverseCut_of_perfect k

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem isUnitIn_coe_iff_isUnit {R : Subalgebra k K} (f : R) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (f : K) ↔ IsUnit f := by
  show (f : K) ∈ R ∧ (f : K) ≠ 0 ∧ (f : K)⁻¹ ∈ R ↔ IsUnit f
  constructor
  · rintro ⟨-, hne, hinv⟩
    have h : f * ⟨(f : K)⁻¹, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hne)
    exact ⟨⟨f, _, h, by rw [mul_comm]; exact h⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    have h1 : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      have := congrArg Subtype.val u.mul_inv
      exact this
    refine ⟨(u : R).2, ?_, ?_⟩
    · intro h0
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    · rw [← eq_inv_of_mul_eq_one_right h1]
      exact ((u⁻¹ : Rˣ) : R).2

theorem exists_regular_system_of_isTransverseCut (hTR : Desingularization.LogResolution.RegularSystemMonomials.RegularOfTransverseCut k) {S₂ : Scheme.{u}} [IsIntegral S₂] (M₂ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S₂ k K) (w : S₂)
    (P : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ξ : Subalgebra k K) (c : ℕ) (hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (M₂.stalkSubalgebra w)) (ht : Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCut P ξ (M₂.stalkSubalgebra w) c)
    (hwξ : M₂.stalkSubalgebra w ≤ ξ) (V : S₂.Opens)
    (hV : ∀ (w' : S₂) (_ : w' ⤳ w) (g : K), g ∈ M₂.stalkSubalgebra w → _root_.Desingularization.LogRegularModels.radical (M₂.stalkSubalgebra w) (P (M₂.stalkSubalgebra w)) = _root_.Desingularization.LogRegularModels.radical (M₂.stalkSubalgebra w) {g} →
      (w' ∈ V ↔ _root_.Desingularization.LogRegularModels.IsUnitIn (M₂.stalkSubalgebra w') g)) :
    ∃ (_ : IsRegularLocalRing (S₂.presheaf.stalk w)) (m : ℕ) (z : Fin m → S₂.presheaf.stalk w)
      (S S' : Finset (Fin m)), Ideal.span (Set.range z) = IsLocalRing.maximalIdeal _ ∧
      ringKrullDim (S₂.presheaf.stalk w) = m ∧ Disjoint S S' ∧
      (∀ (w' : S₂) (h : w' ⤳ w), w' ∈ V ↔ IsUnit (S₂.presheaf.stalkSpecializes h (∏ i ∈ S, z i))) ∧
      ∀ (w' : S₂) (h : w' ⤳ w), M₂.stalkSubalgebra w' ≤ ξ ↔
        ∀ i ∈ S', S₂.presheaf.stalkSpecializes h (z i) ∈ IsLocalRing.maximalIdeal _ := by
  have hloc : ∀ x : S₂, IsLocalRing ↥(M₂.stalkSubalgebra x) := fun x =>
    Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.isLocalRing_stalkSubalgebra M₂ x
  have := hloc w
  obtain ⟨hreg, m, z, S, S', hspan, hdim, hdisj, hrad, hcl⟩ :=
    hTR K P ξ (M₂.stalkSubalgebra w) c hpt ht
  have := hreg
  let e := Desingularization.SemistableReduction.SchemeModels.Normalization.stalkEquivStalkSubalgebra M₂ w
  have hunit : ∀ (w' : S₂) (h : w' ⤳ w) (a : S₂.presheaf.stalk w),
      IsUnit (S₂.presheaf.stalkSpecializes h a) ↔
        _root_.Desingularization.LogRegularModels.IsUnitIn (M₂.stalkSubalgebra w') ((e a : M₂.stalkSubalgebra w) : K) := by
    intro w' h a
    rw [Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.isUnit_iff_isUnit_stalkToField M₂ w',
      Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.stalkToField_stalkSpecializes M₂ h a]
    rfl
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, m, fun i => e.symm (z i), S, S', ?_, ?_, hdisj, ?_, ?_⟩
  · have h1 : (Ideal.span (Set.range z)).map e.symm = Ideal.span (Set.range fun i => e.symm (z i)) := by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    rw [← h1, hspan]
    exact IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv e.symm)
  · rw [← hdim]
    exact RingEquiv.ringKrullDim e
  · intro w' h
    dsimp only
    have hprod : (∏ i ∈ S, e.symm (z i)) = e.symm (∏ i ∈ S, z i) := (map_prod e.symm _ _).symm
    rw [hprod, hunit w' h, RingEquiv.apply_symm_apply]
    exact hV w' h _ (∏ i ∈ S, z i).2 hrad
  · intro w' h
    dsimp only
    have := hloc w'
    have hle : M₂.stalkSubalgebra w ≤ M₂.stalkSubalgebra w' :=
      Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.stalkSubalgebra_le_of_specializes M₂ h
    have hmem : ∀ i, S₂.presheaf.stalkSpecializes h (e.symm (z i)) ∈ IsLocalRing.maximalIdeal _ ↔
        ¬ _root_.Desingularization.LogRegularModels.IsUnitIn (M₂.stalkSubalgebra w') ((z i : M₂.stalkSubalgebra w) : K) := by
      intro i
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit w' h, RingEquiv.apply_symm_apply]
    have hcl' : ∀ f : K, f ∈ _root_.Desingularization.LogRegularModels.spanIn (M₂.stalkSubalgebra w)
        ((fun i => ((z i : M₂.stalkSubalgebra w) : K)) '' ↑S') ↔
        f ∈ M₂.stalkSubalgebra w ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ξ f := by
      intro f
      rw [← hcl]
      simp only [closureIdeal, _root_.Desingularization.LogRegularModels.nonUnits, Set.mem_ofPred_eq]
      exact ⟨fun hf => ⟨hf.1, (hf.2 hwξ).2⟩, fun hf => ⟨hf.1, fun hR => ⟨hR hf.1, hf.2⟩⟩⟩
    have hspanR' : (∀ i ∈ S', ¬ _root_.Desingularization.LogRegularModels.IsUnitIn (M₂.stalkSubalgebra w') ((z i : M₂.stalkSubalgebra w) : K)) →
        ∀ f ∈ _root_.Desingularization.LogRegularModels.spanIn (M₂.stalkSubalgebra w)
          ((fun i => ((z i : M₂.stalkSubalgebra w) : K)) '' ↑S'),
        ∃ hf : f ∈ M₂.stalkSubalgebra w',
          (⟨f, hf⟩ : M₂.stalkSubalgebra w') ∈ IsLocalRing.maximalIdeal (M₂.stalkSubalgebra w') := by
      intro hall f hf
      change f ∈ Submodule.span (M₂.stalkSubalgebra w) _ at hf
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, hi, rfl⟩ := hx
        refine ⟨hle (z i).2, ?_⟩
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnitIn_coe_iff_isUnit]
        exact hall i hi
      | zero =>
        exact ⟨zero_mem _, by convert (IsLocalRing.maximalIdeal (M₂.stalkSubalgebra w')).zero_mem⟩
      | add x y _ _ hx hy =>
        obtain ⟨hx1, hx2⟩ := hx
        obtain ⟨hy1, hy2⟩ := hy
        exact ⟨add_mem hx1 hy1, by convert add_mem hx2 hy2⟩
      | smul a x _ hx =>
        obtain ⟨hx1, hx2⟩ := hx
        have hax : a • x = (a : K) * x := rfl
        refine ⟨by rw [hax]; exact mul_mem (hle a.2) hx1, ?_⟩
        convert Ideal.mul_mem_left _ (⟨a, hle a.2⟩ : M₂.stalkSubalgebra w') hx2 using 1
    simp only [hmem]
    constructor
    · intro hR' i hi hu
      have hzi : ((z i : M₂.stalkSubalgebra w) : K) ∈ _root_.Desingularization.LogRegularModels.spanIn (M₂.stalkSubalgebra w)
          ((fun i => ((z i : M₂.stalkSubalgebra w) : K)) '' ↑S') :=
        Submodule.subset_span ⟨i, Finset.mem_coe.2 hi, rfl⟩
      obtain ⟨hu1, hu2, hu3⟩ := hu
      exact ((hcl' _).1 hzi).2 ⟨hR' hu1, hu2, hR' hu3⟩
    · intro hall r hr
      obtain ⟨a, ha, t, htR, htu, hrt⟩ :=
        Desingularization.LogResolution.RegularSystemMonomials.exists_mul_eq_of_specializes M₂ h hr
      have htξ : _root_.Desingularization.LogRegularModels.IsUnitIn ξ t := by
        by_contra hnt
        obtain ⟨htR', htm⟩ := hspanR' hall t ((hcl' t).2 ⟨htR, hnt⟩)
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnitIn_coe_iff_isUnit] at htm
        exact htm htu
      obtain ⟨-, ht0, htinv⟩ := htξ
      have hr' : r = a * t⁻¹ := by rw [← hrt, mul_inv_cancel_right₀ ht0]
      rw [hr']
      exact mul_mem (hwξ ha) htinv

end Desingularization.LogResolution.RegularSystemMonomials
