import Desingularization.WeakFactorization.Gluing.GluingConditions
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.SemistableReduction.LogChartAlgebra.TrivialLogBlowup
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Gluing
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private lemma spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ (R : Set K)) :
    _root_.Desingularization.LogRegularModels.spanIn R S ⊆ (R : Set K) := by
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx
  have hx' := SetLike.mem_coe.mp hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy => exact R.mul_mem r.2 hy

private lemma coe_ne_zero_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) :
    (b : K) ≠ 0 := by
  intro h
  apply hb
  have : b = 0 := Subtype.ext h
  rw [this]
  exact p.zero_mem

private lemma frac_of_mem_span_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime)
    {S : Set K} (hS : ∀ f ∈ S, ∃ a ∈ p, ∃ b ∉ p, f = (a : K) / b) {x : K}
    (hx : x ∈ Submodule.span
      (_root_.Desingularization.LogRegularModels.localizationAt A p) S) :
    ∃ a ∈ p, ∃ b ∉ p, x = (a : K) / b := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS y hy
  | zero => exact ⟨0, p.zero_mem, 1, (Ideal.ne_top_iff_one p).mp hp.ne_top, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := hy
    obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := hz
    refine ⟨a₁ * b₂ + b₁ * a₂, p.add_mem (p.mul_mem_right _ ha₁) (p.mul_mem_left _ ha₂), b₁ * b₂,
      fun h => (hp.mem_or_mem h).elim hb₁ hb₂, ?_⟩
    rw [div_add_div _ _ (coe_ne_zero_of_not_mem hb₁) (coe_ne_zero_of_not_mem hb₂)]
    push_cast
    rfl
  | smul r y _ hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    obtain ⟨c, d, hd, hr⟩ :=
      (_root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hp).mp r.2
    refine ⟨c * a, p.mul_mem_left _ ha, d * b, fun h => (hp.mem_or_mem h).elim hd hb, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul, hr, div_mul_div_comm]
    push_cast
    rfl

theorem exists_isUnitIn_of_one_mem {V : _root_.Desingularization.LogRegularModels.Model k K} (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety V) {R : Subalgebra k K} (hR : R ∈ V)
    {S : Set K} (hS : S ⊆ (R : Set K)) (h1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R S) : ∃ f ∈ S, _root_.Desingularization.LogRegularModels.IsUnitIn R f := by
  unfold _root_.Desingularization.LogRegularModels.IsNormalVariety at hV
  obtain ⟨⟨s, -, -, -, hVs⟩, -⟩ := hV
  rw [hVs] at hR
  obtain ⟨A, -, p, hp, rfl⟩ := Set.mem_iUnion₂.mp hR
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hfr : ∀ f ∈ S, ∃ a ∈ p, ∃ b ∉ p, f = (a : K) / b := by
    intro f hf
    obtain ⟨a, b, hb, hab⟩ :=
      (_root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hp).mp
        (hS hf)
    refine ⟨a, ?_, b, hb, hab⟩
    by_contra ha
    apply hno f hf
    refine ⟨hS hf, ?_, ?_⟩
    · rw [hab]
      exact div_ne_zero (coe_ne_zero_of_not_mem ha) (coe_ne_zero_of_not_mem hb)
    · rw [hab, inv_div]
      exact (_root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff
        hp).mpr ⟨b, a, ha, rfl⟩
  unfold _root_.Desingularization.LogRegularModels.spanIn at h1
  obtain ⟨a, ha, b, hb, hab⟩ := frac_of_mem_span_localizationAt hp hfr (SetLike.mem_coe.mp h1)
  have hba : (b : K) = a := by
    rw [eq_div_iff (coe_ne_zero_of_not_mem hb), one_mul] at hab
    exact hab
  exact hb (Subtype.ext hba ▸ ha)

theorem one_mem_of_isUnitIn {R : Subalgebra k K} {T : Set K} {f : K} (hf : f ∈ _root_.Desingularization.LogRegularModels.spanIn R T) (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R f) :
    (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R T := by
  obtain ⟨-, hf0, hfinv⟩ := hu
  unfold _root_.Desingularization.LogRegularModels.spanIn at hf ⊢
  have h := Submodule.smul_mem _ (⟨f⁻¹, hfinv⟩ : R) (SetLike.mem_coe.mp hf)
  rw [Subalgebra.smul_def, smul_eq_mul] at h
  simp only [inv_mul_cancel₀ hf0] at h
  exact h

theorem isUnitIn_of_dominates {R R1 : Subalgebra k K} (hd : _root_.Desingularization.LogRegularModels.Dominates R R1) {f : K} (hf : f ∈ R1) (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R f) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R1 f := by
  unfold _root_.Desingularization.LogRegularModels.Dominates at hd
  by_contra hn
  exact (@hd.2 f ⟨hf, hn⟩).2 hu

theorem ideal_subset {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) : J R ⊆ (R : Set K) := by
  unfold _root_.Desingularization.LogRegularModels.IsNormalVariety at hW
  obtain ⟨⟨s, -, -, hA, hWs⟩, -⟩ := hW
  have hR' := hR
  rw [hWs] at hR'
  obtain ⟨A, hAs, p, hp, hRp⟩ := Set.mem_iUnion₂.mp hR'
  have hsub : _root_.Desingularization.LogRegularModels.spec A ⊆ W := by
    rw [hWs]
    exact Set.subset_biUnion_of_mem (u := fun B => _root_.Desingularization.LogRegularModels.spec B) hAs
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A (hA A hAs) hsub
  rw [hJS R ⟨p, hp, hRp⟩]
  apply spanIn_subset_of_subset
  intro x hx
  rw [hRp]
  exact _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt A p (hSA hx)

end

theorem one_mem_pull_of_one_mem_pull_pull : PullbackPullbackUnit.{u} := by
  intro k K _ _ _ _ W X V J R hW hJ hX hV hR h1
  unfold _root_.Desingularization.LogRegularModels.pullback at h1 ⊢
  have hT1 : ∀ R1 : Subalgebra k K,
      {g | ∃ R2 ∈ W, _root_.Desingularization.LogRegularModels.Dominates R1 R2 ∧ g ∈ J R2} ⊆ (R1 : Set K) := by
    rintro R1 g ⟨R2, hR2, hd, hg⟩
    exact hd.1 (ideal_subset hW hJ hR2 hg)
  have hT : {f | ∃ R1 ∈ X, _root_.Desingularization.LogRegularModels.Dominates R R1 ∧
      f ∈ _root_.Desingularization.LogRegularModels.spanIn R1 {g | ∃ R2 ∈ W, _root_.Desingularization.LogRegularModels.Dominates R1 R2 ∧ g ∈ J R2}} ⊆ (R : Set K) := by
    rintro f ⟨R1, -, hd, hf⟩
    exact hd.1 (spanIn_subset_of_subset (hT1 R1) hf)
  obtain ⟨f, ⟨R1, hR1, hd, hf⟩, hu⟩ := exists_isUnitIn_of_one_mem hV hR hT h1
  have hu1 := isUnitIn_of_dominates hd (spanIn_subset_of_subset (hT1 R1) hf) hu
  obtain ⟨g, ⟨R2, hR2, hd2, hg⟩, hug⟩ :=
    exists_isUnitIn_of_one_mem hX hR1 (hT1 R1) (one_mem_of_isUnitIn hf hu1)
  refine one_mem_of_isUnitIn (f := g) ?_ ⟨hd.1 hug.1, hug.2.1, hd.1 hug.2.2⟩
  unfold _root_.Desingularization.LogRegularModels.spanIn
  exact Submodule.subset_span ⟨R2, hR2, ⟨hd2.1.trans hd.1, fun x hx => hd.2 (hd2.2 hx)⟩, hg⟩

theorem weight_variable_mem_weightRange : WeightedVarietyAtLambda.{u} := by
  intro k K L _ _ _ _ _ _ F Y I Wd R0 C N' hC hN j hj
  unfold ToricChart.IsChartAt at hC
  obtain ⟨-, -, -, hW, -⟩ := hC
  unfold ToricChart.WeightsAdmissible at hW
  unfold ToricChart.IsNormalized at hN
  unfold ToricTowers.IsVariableCoordinate at hj
  have h0 : C.coordWeight j ≠ 0 := hW.1 j hj.1 hj.2
  have hb : |C.coordWeight j| ≤ (N' : ℤ) := hN.1 j
  have hw : C.weight (ToricTowers.variableExponent C j) = C.coordWeight j := by
    simp [ToricTowers.variableExponent, ToricChart.weight, ToricChart.weightHom, Pi.single_apply]
  rw [hw]
  unfold weightRange
  rw [Finset.mem_erase, Finset.mem_Icc]
  exact ⟨h0, abs_le.mp hb⟩

end Desingularization.WeakFactorization.Gluing
