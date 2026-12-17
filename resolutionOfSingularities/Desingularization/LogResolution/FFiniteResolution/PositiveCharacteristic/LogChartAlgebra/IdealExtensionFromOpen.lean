import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ClosureExtensionOfIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h; exact le_localizationAt A p

theorem spanIn_mono {B R : Subalgebra k K} (h : B ≤ R) (S : Set K) : spanIn B S ⊆ spanIn R S := by
  intro x hx
  have : x ∈ span R (spanIn B S) := subset_span hx
  rw [spanIn, span_span_of_le h S] at this; exact this

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem not_isUnitIn_localizationAt_of_mem {B : Subalgebra k K} {q : Ideal B} (hq : q.IsPrime) {y : B} (hy : y ∈ q) :
    ¬ IsUnitIn (localizationAt B q) (y : K) := by
  rintro ⟨-, h0, hinv⟩
  obtain ⟨a, c, hc, he⟩ := (mem_localizationAt hq).1 hinv
  have hc0 := coe_ne_zero_of_notMem hc
  have h1 : (y : K)⁻¹ * c = a := (eq_div_iff hc0).1 he
  have e : (c : K) = a * y := by
    calc (c : K) = (y : K) * ((y : K)⁻¹ * c) := by rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
      _ = a * y := by rw [h1, mul_comm]
  have : c = a * y := Subtype.ext (by rw [e]; rfl)
  exact hc (this ▸ q.mul_mem_left a hy)

section
variable {V : BirationalSpace k K} {J : IdealSheaf k K}

theorem exists_isAffineChart_eq_spanIn (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {R} (hR : R ∈ V) :
    ∃ A, IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V ∧ ∃ S : Set K, S ⊆ A ∧ ∀ R' ∈ spec A, J R' = spanIn R' S := by
  obtain ⟨A, hA, hRA, hAV⟩ := hVr.pt hV hR
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAV
  exact ⟨A, hA, hRA, hAV, S, hSA, hS⟩

theorem mul_mem_of_isCoherentIdeal (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {R} (hR : R ∈ V) {x f : K} (hx : x ∈ R)
    (hf : f ∈ J R) : x * f ∈ J R := by
  obtain ⟨A, -, hRA, -, S, -, hS⟩ := exists_isAffineChart_eq_spanIn hVr hV hJ hR
  rw [hS R hRA] at hf ⊢
  exact (span R S).smul_mem ⟨x, hx⟩ hf

theorem add_mem_of_isCoherentIdeal (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {R} (hR : R ∈ V) {x f : K} (hx : x ∈ J R)
    (hf : f ∈ J R) : x + f ∈ J R := by
  obtain ⟨A, -, hRA, -, S, -, hS⟩ := exists_isAffineChart_eq_spanIn hVr hV hJ hR
  rw [hS R hRA] at hf hx ⊢
  exact (span R S).add_mem hx hf

theorem zero_mem_of_isCoherentIdeal (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {R} (hR : R ∈ V) : (0 : K) ∈ J R := by
  obtain ⟨A, -, hRA, -, S, -, hS⟩ := exists_isAffineChart_eq_spanIn hVr hV hJ hR
  rw [hS R hRA]; exact (span R S).zero_mem

theorem subset_of_isCoherentIdeal (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {R} (hR : R ∈ V) : J R ⊆ R := by
  obtain ⟨A, -, hRA, -, S, hSA, hS⟩ := exists_isAffineChart_eq_spanIn hVr hV hJ hR
  rw [hS R hRA]
  exact mem_of_mem_span_of_subset (fun x hx => le_of_mem_spec hRA (hSA hx))

theorem mul_mem_extendFromOpen (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {R : Subalgebra k K} {x f : K} (hx : x ∈ R)
    (hf : f ∈ extendFromOpen V J R) : x * f ∈ extendFromOpen V J R :=
  ⟨mul_mem hx hf.1, fun R' hR' hle => mul_mem_of_isCoherentIdeal hVr hV hJ hR' (hle hx) (hf.2 R' hR' hle)⟩

theorem add_mem_extendFromOpen (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {R : Subalgebra k K} {x f : K}
    (hx : x ∈ extendFromOpen V J R) (hf : f ∈ extendFromOpen V J R) : x + f ∈ extendFromOpen V J R :=
  ⟨add_mem hx.1 hf.1, fun R' hR' hle => add_mem_of_isCoherentIdeal hVr hV hJ hR' (hx.2 R' hR' hle) (hf.2 R' hR' hle)⟩

theorem zero_mem_extendFromOpen (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) (R : Subalgebra k K) : (0 : K) ∈ extendFromOpen V J R :=
  ⟨zero_mem _, fun R' hR' _ => zero_mem_of_isCoherentIdeal hVr hV hJ hR'⟩

theorem spanIn_extendFromOpen_subset (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) (R : Subalgebra k K) :
    spanIn R (extendFromOpen V J R) ⊆ extendFromOpen V J R := by
  intro f hf
  induction hf using span_induction with
  | mem x hx => exact hx
  | zero => exact zero_mem_extendFromOpen hVr hV hJ R
  | add x y _ _ a b => exact add_mem_extendFromOpen hVr hV hJ a b
  | smul r x _ a => exact mul_mem_extendFromOpen hVr hV hJ r.2 a

theorem extendFromOpen_mono {A R : Subalgebra k K} (h : A ≤ R) : extendFromOpen V J A ⊆ extendFromOpen V J R :=
  fun _ hf => ⟨h hf.1, fun R' hR' hle => hf.2 R' hR' (h.trans hle)⟩

theorem extendFromOpen_eq_spanIn (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {A R : Subalgebra k K} {S : Set K}
    (hAR : A ≤ R) (hS : S ⊆ extendFromOpen V J A) (hkey : extendFromOpen V J R ⊆ spanIn R (extendFromOpen V J A))
    (hI : extendFromOpen V J A ⊆ spanIn R S) : extendFromOpen V J R = spanIn R S := by
  apply le_antisymm
  · intro f hf
    have h1 := hkey hf
    have h2 : span R (extendFromOpen V J A) ≤ span R S := span_le.2 hI
    exact h2 h1
  · intro f hf
    apply spanIn_extendFromOpen_subset hVr hV hJ R
    exact (span_mono (hS.trans (extendFromOpen_mono hAR)) : span R S ≤ span R (extendFromOpen V J R)) hf
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ClosureExtensionOfIdeal
