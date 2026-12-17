import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem le_of_mem_spec {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h; exact le_localizationAt A p

theorem span_mono_of_le {B R : Subalgebra vk.integer K} (h : B ≤ R) (S : Set K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span B S ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S := by
  intro x hx
  have : x ∈ Submodule.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span B S) := subset_span hx
  rw [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span, span_span_of_le h S] at this; exact this

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R 1 := ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem not_isUnitIn_localizationAt_of_mem {B : Subalgebra vk.integer K} {q : Ideal B} (hq : q.IsPrime) {y : B} (hy : y ∈ q) :
    ¬ IsUnitIn (localizationAt B q) (y : K) := by
  rintro ⟨-, h0, hinv⟩
  obtain ⟨a, c, hc, he⟩ := (mem_localizationAt_iff hq).1 hinv
  have hc0 := coe_ne_zero_of_not_mem hc
  have h1 : (y : K)⁻¹ * c = a := (eq_div_iff hc0).1 he
  have e : (c : K) = a * y := by
    calc (c : K) = (y : K) * ((y : K)⁻¹ * c) := by rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
      _ = a * y := by rw [h1, mul_comm]
  have : c = a * y := Subtype.ext (by rw [e]; rfl)
  exact hc (this ▸ q.mul_mem_left a hy)

section
variable {V : ModelSpace vk K} {J : IdealSheaf vk K}

theorem exists_affineChart_idealSheaf_eq_span (hVr : VarietyProperties vk) (hV : IsSeparatedVariety V) (hJ : IsCoherentIdealSheaf V J) {R} (hR : R ∈ V) :
    ∃ A, IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V ∧ ∃ S : Set K, S ⊆ A ∧ ∀ R' ∈ spec A, J R' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' S := by
  obtain ⟨A, hA, hRA, hAV⟩ := hVr.pt hV hR
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAV
  exact ⟨A, hA, hRA, hAV, S, hSA, hS⟩

theorem idealSheaf_mul_mem (hVr : VarietyProperties vk) (hV : IsSeparatedVariety V) (hJ : IsCoherentIdealSheaf V J) {R} (hR : R ∈ V) {x f : K} (hx : x ∈ R)
    (hf : f ∈ J R) : x * f ∈ J R := by
  obtain ⟨A, -, hRA, -, S, -, hS⟩ := exists_affineChart_idealSheaf_eq_span hVr hV hJ hR
  rw [hS R hRA] at hf ⊢
  exact (Submodule.span R S).smul_mem ⟨x, hx⟩ hf

theorem idealSheaf_add_mem (hVr : VarietyProperties vk) (hV : IsSeparatedVariety V) (hJ : IsCoherentIdealSheaf V J) {R} (hR : R ∈ V) {x f : K} (hx : x ∈ J R)
    (hf : f ∈ J R) : x + f ∈ J R := by
  obtain ⟨A, -, hRA, -, S, -, hS⟩ := exists_affineChart_idealSheaf_eq_span hVr hV hJ hR
  rw [hS R hRA] at hf hx ⊢
  exact (Submodule.span R S).add_mem hx hf

theorem idealSheaf_zero_mem (hVr : VarietyProperties vk) (hV : IsSeparatedVariety V) (hJ : IsCoherentIdealSheaf V J) {R} (hR : R ∈ V) : (0 : K) ∈ J R := by
  obtain ⟨A, -, hRA, -, S, -, hS⟩ := exists_affineChart_idealSheaf_eq_span hVr hV hJ hR
  rw [hS R hRA]; exact (Submodule.span R S).zero_mem

theorem idealSheaf_subset (hVr : VarietyProperties vk) (hV : IsSeparatedVariety V) (hJ : IsCoherentIdealSheaf V J) {R} (hR : R ∈ V) : J R ⊆ R := by
  obtain ⟨A, -, hRA, -, S, hSA, hS⟩ := exists_affineChart_idealSheaf_eq_span hVr hV hJ hR
  rw [hS R hRA]
  exact mem_of_mem_span_of_subset (fun x hx => le_of_mem_spec hRA (hSA hx))

theorem extendFrom_mul_mem (hVr : VarietyProperties vk) (hV : IsSeparatedVariety V) (hJ : IsCoherentIdealSheaf V J) {R : Subalgebra vk.integer K} {x f : K} (hx : x ∈ R)
    (hf : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J R) : x * f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J R :=
  ⟨mul_mem hx hf.1, fun R' hR' hle => idealSheaf_mul_mem hVr hV hJ hR' (hle hx) (hf.2 R' hR' hle)⟩

theorem extendFrom_add_mem (hVr : VarietyProperties vk) (hV : IsSeparatedVariety V) (hJ : IsCoherentIdealSheaf V J) {R : Subalgebra vk.integer K} {x f : K}
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J R) (hf : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J R) : x + f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J R :=
  ⟨add_mem hx.1 hf.1, fun R' hR' hle => idealSheaf_add_mem hVr hV hJ hR' (hx.2 R' hR' hle) (hf.2 R' hR' hle)⟩

theorem extendFrom_zero_mem (hVr : VarietyProperties vk) (hV : IsSeparatedVariety V) (hJ : IsCoherentIdealSheaf V J) (R : Subalgebra vk.integer K) : (0 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J R :=
  ⟨zero_mem _, fun R' hR' _ => idealSheaf_zero_mem hVr hV hJ hR'⟩

theorem span_extendFrom_subset (hVr : VarietyProperties vk) (hV : IsSeparatedVariety V) (hJ : IsCoherentIdealSheaf V J) (R : Subalgebra vk.integer K) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J R) ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J R := by
  intro f hf
  induction hf using span_induction with
  | mem x hx => exact hx
  | zero => exact extendFrom_zero_mem hVr hV hJ R
  | add x y _ _ a b => exact extendFrom_add_mem hVr hV hJ a b
  | smul r x _ a => exact extendFrom_mul_mem hVr hV hJ r.2 a

theorem extendFrom_mono {A R : Subalgebra vk.integer K} (h : A ≤ R) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J A ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J R :=
  fun _ hf => ⟨h hf.1, fun R' hR' hle => hf.2 R' hR' (h.trans hle)⟩

theorem extendFrom_eq_span (hVr : VarietyProperties vk) (hV : IsSeparatedVariety V) (hJ : IsCoherentIdealSheaf V J) {A R : Subalgebra vk.integer K} {S : Set K}
    (hAR : A ≤ R) (hS : S ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J A) (hkey : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J R ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J A))
    (hI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J A ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S := by
  apply le_antisymm
  · intro f hf
    have h1 := hkey hf
    have h2 : Submodule.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J A) ≤ Submodule.span R S := span_le.2 hI
    exact h2 h1
  · intro f hf
    apply span_extendFrom_subset hVr hV hJ R
    exact (span_mono (hS.trans (extendFrom_mono hAR)) : Submodule.span R S ≤ Submodule.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J R)) hf
end
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties
