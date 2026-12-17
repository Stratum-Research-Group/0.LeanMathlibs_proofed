import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.RadicalsOfSpans
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.LocalIdealGenerators
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u
section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem le_of_mem_spec {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.le_of_mem_spec h

theorem span_span_of_le {A B : Subalgebra vk.integer K} (h : A ≤ B) (T : Set K) : span B (span A T) = span B T :=
  Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.span_span_of_le h T

def logCoordOfRadEq {R : Subalgebra vk.integer K} {π₁ π₂ : Set K} (C : LogCoordinates R π₁) (h : radical R π₁ = radical R π₂) : LogCoordinates R π₂ :=
  { C with bdry := by obtain ⟨a₀, h1, h2, h3⟩ := C.bdry; exact ⟨a₀, h1, h2, h.symm.trans h3⟩ }

theorem isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R (1 : K) := ⟨one_mem _, one_ne_zero, by simp⟩

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_of_mul_isUnitIn_left {R : Subalgebra vk.integer K} {b c : K} (hb : b ∈ R) (hc : c ∈ R) (h : IsUnitIn R (b * c)) : IsUnitIn R b := by
  have hb0 : b ≠ 0 := fun h0 => h.2.1 (by simp [h0])
  have hc0 : c ≠ 0 := fun h0 => h.2.1 (by simp [h0])
  refine ⟨hb, hb0, ?_⟩
  have e : b⁻¹ = c * (b * c)⁻¹ := by field_simp
  rw [e]; exact mul_mem hc h.2.2

theorem isUnitIn_prod {R : Subalgebra vk.integer K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isUnitIn_one R
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isUnitIn_of_isUnitIn_prod {R : Subalgebra vk.integer K} {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ R)
    (h : IsUnitIn R (∏ i ∈ s, f i)) {i : ι} (hi : i ∈ s) : IsUnitIn R (f i) := by
  classical
  rw [← Finset.mul_prod_erase s f hi] at h
  exact isUnitIn_of_mul_isUnitIn_left (hf i hi) (prod_mem fun j hj => hf j (Finset.mem_of_mem_erase hj)) h

theorem le_normalization (A : Subalgebra vk.integer K) : A ≤ GlobalPrincipalization.normalization A := by
  intro x hx
  have : IsIntegral A (algebraMap A K ⟨x, hx⟩) := isIntegral_algebraMap
  exact Algebra.subset_adjoin this

theorem eq_zero_of_mem_span_zero {R : Subalgebra vk.integer K} {f : K} (h : f ∈ span R {(0 : K)}) : f = 0 := by
  unfold span at h; rw [Submodule.span_singleton_eq_bot.2 rfl] at h; exact h

end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem idealMul_apply (I J : IdealSheaf vk K) (R : Subalgebra vk.integer K) : idealMul I J R = span R (I R * J R) := by
  unfold idealMul; congr 1; ext f; simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor <;> rintro ⟨a, ha, b, hb, e⟩ <;> exact ⟨a, ha, b, hb, e.symm⟩

theorem idealPow_apply (I : IdealSheaf vk K) (n : ℕ) (R : Subalgebra vk.integer K) : idealPow I n R = span R (I R ^ n) := by
  unfold idealPow span; rw [Submodule.span_pow]

def IsGeneratedOnChart (A : Subalgebra vk.integer K) (V V₀ : IdealSheaf vk K) : Prop := V₀ A ⊆ A ∧ ∀ R ∈ spec A, V R = span R (V₀ A)

theorem isGeneratedOnChart_of_isGeneratedOn {A : Subalgebra vk.integer K} {J : IdealSheaf vk K} {S : Set K} (h : IsGeneratedOn A J S) : IsGeneratedOnChart A J (fun _ => S) := h

theorem isGeneratedOn_of_isGeneratedOnChart {A : Subalgebra vk.integer K} {V V₀ : IdealSheaf vk K} (h : IsGeneratedOnChart A V V₀) : IsGeneratedOn A V (V₀ A) := h

theorem isGeneratedOnChart_idealMul {A : Subalgebra vk.integer K} {I I₀ J J₀ : IdealSheaf vk K} (hI : IsGeneratedOnChart A I I₀) (hJ : IsGeneratedOnChart A J J₀) :
    IsGeneratedOnChart A (idealMul I J) (idealMul I₀ J₀) := by
  refine ⟨?_, fun R hR => ?_⟩
  · rw [idealMul_apply]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.span_subset_of_subset (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.mul_subset_of_subset hI.1 hJ.1)
  · rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.idealMul_eq_span_mul (hI.2 R hR) (hJ.2 R hR), idealMul_apply, span_span_of_le (le_of_mem_spec hR)]

theorem isGeneratedOnChart_idealAdd {A : Subalgebra vk.integer K} {I I₀ J J₀ : IdealSheaf vk K} (hI : IsGeneratedOnChart A I I₀) (hJ : IsGeneratedOnChart A J J₀) :
    IsGeneratedOnChart A (idealAdd I J) (idealAdd I₀ J₀) := by
  refine ⟨?_, fun R hR => ?_⟩
  · exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.span_subset_of_subset (Set.union_subset hI.1 hJ.1)
  · rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.idealAdd_eq_span_union (hI.2 R hR) (hJ.2 R hR)]; show _ = span R (span A _); rw [span_span_of_le (le_of_mem_spec hR)]

theorem isGeneratedOnChart_idealPow {A : Subalgebra vk.integer K} {I I₀ : IdealSheaf vk K} (hI : IsGeneratedOnChart A I I₀) (n : ℕ) :
    IsGeneratedOnChart A (idealPow I n) (idealPow I₀ n) := by
  refine ⟨?_, fun R hR => ?_⟩
  · rw [idealPow_apply]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.span_subset_of_subset (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.pow_subset_of_subset hI.1 n)
  · rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.idealPow_eq_span_pow (hI.2 R hR), idealPow_apply, span_span_of_le (le_of_mem_spec hR)]

theorem isGeneratedOnChart_weightedCenterIdeal {A : Subalgebra vk.integer K} {J J₀ E E₀ I I₀ : IdealSheaf vk K} (hJ : IsGeneratedOnChart A J J₀) (hE : IsGeneratedOnChart A E E₀)
    (hI : IsGeneratedOnChart A I I₀) (e b : ℕ) : IsGeneratedOnChart A (weightedCenterIdeal J E I e b) (weightedCenterIdeal J₀ E₀ I₀ e b) :=
  isGeneratedOnChart_idealMul hJ (isGeneratedOnChart_idealAdd hE (isGeneratedOnChart_idealAdd (isGeneratedOnChart_idealMul (isGeneratedOnChart_idealPow hJ e) hI) (isGeneratedOnChart_idealPow hJ (e + b))))

theorem mem_radical_of_forall_mem_spec (hB : SpecLocalizationProperties vk) {A : Subalgebra vk.integer K} {T : Set K} (hT : T ⊆ A) {x : K}
    (h : ∀ R ∈ spec A, x ∈ radical R (span R T)) : x ∈ radical A T := by
  have h' : ∀ R ∈ spec A, x ∈ span R (radical A T) := fun R hR => by
    rw [← Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.radical_span_eq_span_radical_of_mem_spec hB hR hT]; exact h R hR
  rw [← Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.span_radical hT]; exact hB.span_local.2 h'

theorem mem_span_singleton_mul_iff {V : Subalgebra vk.integer K} {X : Set K} {u w : K} (hu : u ≠ 0) :
    w ∈ span V ({u} * X) ↔ w / u ∈ span V X := by
  have e : ({u} * X : Set K) = (LinearMap.mulLeft V u) '' X := by
    rw [Set.singleton_mul]; rfl
  unfold span; rw [e, Submodule.span_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : (LinearMap.mulLeft V u) y / u = y := by
      rw [LinearMap.mulLeft_apply]; field_simp
    rw [this]; exact hy
  · intro hw
    refine ⟨w / u, hw, ?_⟩
    rw [LinearMap.mulLeft_apply]; field_simp

end
end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.LocalIdealGenerators
