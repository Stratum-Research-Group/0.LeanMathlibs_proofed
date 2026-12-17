import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
namespace Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact le_localizationAt A p

theorem spanIn_mono {B R : Subalgebra k K} (h : B ≤ R) (S : Set K) : Desingularization.LogRegularModels.spanIn B S ⊆ Desingularization.LogRegularModels.spanIn R S := by
  intro x hx
  have hmem : x ∈ span R (Desingularization.LogRegularModels.spanIn B S) := subset_span hx
  rw [Desingularization.LogRegularModels.spanIn, span_coe_span_of_le h S] at hmem
  exact hmem

theorem isU_mul {R : Subalgebra k K} {x y : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hy : Desingularization.LogRegularModels.IsUnitIn R y) : Desingularization.LogRegularModels.IsUnitIn R (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

theorem isU_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R 1 :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem not_isUnitIn_localizationAt_of_mem_prime {B : Subalgebra k K} {q : Ideal B} (hq : q.IsPrime) {y : B} (hy : y ∈ q) :
    ¬ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt B q) (y : K) := by
  rintro ⟨-, h0, hinv⟩
  obtain ⟨a, c, hc, he⟩ := (mem_localizationAt_iff hq).1 hinv
  have hc0 := coe_ne_zero_of_not_mem hc
  have h1 : (y : K)⁻¹ * c = a := (eq_div_iff hc0).1 he
  have e : (c : K) = a * y := by
    calc (c : K) = (y : K) * ((y : K)⁻¹ * c) := by rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
      _ = a * y := by rw [h1, mul_comm]
  have hca : c = a * y := Subtype.ext (by rw [e]; rfl)
  exact hc (hca ▸ q.mul_mem_left a hy)

section
variable {V : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K}

theorem exists_chart_ideal_eq_spanIn (hVr : NormalVarietyProperties k) (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) {R} (hR : R ∈ V) :
    ∃ A, Desingularization.LogRegularModels.IsAffineChart A ∧ R ∈ Desingularization.LogRegularModels.spec A ∧ Desingularization.LogRegularModels.spec A ⊆ V ∧ ∃ S : Set K, S ⊆ A ∧ ∀ R' ∈ Desingularization.LogRegularModels.spec A, J R' = Desingularization.LogRegularModels.spanIn R' S := by
  obtain ⟨A, hA, hRA, hAV⟩ := hVr.pt hV hR
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAV
  exact ⟨A, hA, hRA, hAV, S, hSA, hS⟩

theorem mul_mem_ideal (hVr : NormalVarietyProperties k) (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) {R} (hR : R ∈ V) {x f : K} (hx : x ∈ R)
    (hf : f ∈ J R) : x * f ∈ J R := by
  obtain ⟨A, -, hRA, -, S, -, hS⟩ := exists_chart_ideal_eq_spanIn hVr hV hJ hR
  rw [hS R hRA] at hf ⊢
  exact (span R S).smul_mem ⟨x, hx⟩ hf

theorem add_mem_ideal (hVr : NormalVarietyProperties k) (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) {R} (hR : R ∈ V) {x f : K} (hx : x ∈ J R)
    (hf : f ∈ J R) : x + f ∈ J R := by
  obtain ⟨A, -, hRA, -, S, -, hS⟩ := exists_chart_ideal_eq_spanIn hVr hV hJ hR
  rw [hS R hRA] at hf hx ⊢
  exact (span R S).add_mem hx hf

theorem zero_mem_ideal (hVr : NormalVarietyProperties k) (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) {R} (hR : R ∈ V) : (0 : K) ∈ J R := by
  obtain ⟨A, -, hRA, -, S, -, hS⟩ := exists_chart_ideal_eq_spanIn hVr hV hJ hR
  rw [hS R hRA]
  exact (span R S).zero_mem

theorem ideal_subset (hVr : NormalVarietyProperties k) (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) {R} (hR : R ∈ V) : J R ⊆ R := by
  obtain ⟨A, -, hRA, -, S, hSA, hS⟩ := exists_chart_ideal_eq_spanIn hVr hV hJ hR
  rw [hS R hRA]
  exact mem_of_mem_span_of_subset (fun x hx => le_of_mem_spec hRA (hSA hx))

theorem mul_mem_extendByClosure (hVr : NormalVarietyProperties k) (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) {R : Subalgebra k K} {x f : K} (hx : x ∈ R)
    (hf : f ∈ Desingularization.LogRegularModels.extendByClosure V J R) : x * f ∈ Desingularization.LogRegularModels.extendByClosure V J R :=
  ⟨mul_mem hx hf.1, fun R' hR' hle => mul_mem_ideal hVr hV hJ hR' (hle hx) (hf.2 R' hR' hle)⟩

theorem add_mem_closeUp (hVr : NormalVarietyProperties k) (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) {R : Subalgebra k K} {x f : K}
    (hx : x ∈ Desingularization.LogRegularModels.extendByClosure V J R) (hf : f ∈ Desingularization.LogRegularModels.extendByClosure V J R) : x + f ∈ Desingularization.LogRegularModels.extendByClosure V J R :=
  ⟨add_mem hx.1 hf.1, fun R' hR' hle => add_mem_ideal hVr hV hJ hR' (hx.2 R' hR' hle) (hf.2 R' hR' hle)⟩

theorem zero_mem_closeUp (hVr : NormalVarietyProperties k) (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) (R : Subalgebra k K) :
    (0 : K) ∈ Desingularization.LogRegularModels.extendByClosure V J R :=
  ⟨zero_mem _, fun R' hR' _ => zero_mem_ideal hVr hV hJ hR'⟩

theorem spanIn_closeUp_subset (hVr : NormalVarietyProperties k) (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) (R : Subalgebra k K) :
    Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.extendByClosure V J R) ⊆ Desingularization.LogRegularModels.extendByClosure V J R := by
  intro f hf
  induction hf using span_induction with
  | mem x hx => exact hx
  | zero => exact zero_mem_closeUp hVr hV hJ R
  | add x y _ _ a b => exact add_mem_closeUp hVr hV hJ a b
  | smul r x _ a => exact mul_mem_extendByClosure hVr hV hJ r.2 a

theorem closeUp_mono {A R : Subalgebra k K} (h : A ≤ R) : Desingularization.LogRegularModels.extendByClosure V J A ⊆ Desingularization.LogRegularModels.extendByClosure V J R :=
  fun _ hf => ⟨h hf.1, fun R' hR' hle => hf.2 R' hR' (h.trans hle)⟩

theorem closeUp_eq_spanIn (hVr : NormalVarietyProperties k) (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) {A R : Subalgebra k K} {S : Set K}
    (hAR : A ≤ R) (hS : S ⊆ Desingularization.LogRegularModels.extendByClosure V J A) (hkey : Desingularization.LogRegularModels.extendByClosure V J R ⊆ Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.extendByClosure V J A))
    (hI : Desingularization.LogRegularModels.extendByClosure V J A ⊆ Desingularization.LogRegularModels.spanIn R S) : Desingularization.LogRegularModels.extendByClosure V J R = Desingularization.LogRegularModels.spanIn R S := by
  apply le_antisymm
  · intro f hf
    have h1 := hkey hf
    have h2 : span R (Desingularization.LogRegularModels.extendByClosure V J A) ≤ span R S := span_le.2 hI
    exact h2 h1
  · intro f hf
    apply spanIn_closeUp_subset hVr hV hJ R
    exact (span_mono (hS.trans (closeUp_mono hAR)) : span R S ≤ span R (Desingularization.LogRegularModels.extendByClosure V J R)) hf
end
end Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties
