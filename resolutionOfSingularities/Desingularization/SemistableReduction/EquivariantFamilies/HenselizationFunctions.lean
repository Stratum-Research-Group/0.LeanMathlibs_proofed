import Desingularization.SemistableReduction.EquivariantFamilies.CenterSubalgebraPolynomial
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions

namespace HenselianRepresentableSubalgebra
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem mem_of_mem_coeffs (A : Subalgebra k Ω) (Q : Polynomial Ω) (hQ : ∀ n, Q.coeff n ∈ A) :
    ∀ c ∈ Q.coeffs, c ∈ A := fun c hc => by
  obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc
  exact hQ n

theorem exists_isHenselianFunctionWithResidue_div_eval_root [CompleteSpace Ω] (A : Subalgebra k Ω) (hA : ∀ f ∈ A, ‖f‖ ≤ 1)
    (G Q₁ Q₂ : Polynomial Ω) (θ₀ θ : Ω)
    (hG : ∀ n, G.coeff n ∈ A) (h1 : ∀ n, Q₁.coeff n ∈ A) (h2 : ∀ n, Q₂.coeff n ∈ A)
    (hθ₀ : θ₀ ∈ A) (hGθ : G.eval θ = 0) (hθ : ‖θ - θ₀‖ < 1)
    (hGθ₀ : ‖G.eval θ₀‖ < 1) (hd : ((derivative G).eval θ₀)⁻¹ ∈ A) (hd1 : (derivative G).eval θ₀ ≠ 0)
    (hq : (Q₂.eval θ₀)⁻¹ ∈ A) (hq1 : Q₂.eval θ₀ ≠ 0) (hz : Q₁.eval θ₀ / Q₂.eval θ₀ ∈ A) :
    ∃ F : (A →+* Ω) → Ω, Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (HenselianRepresentation.idealNormLtOne A) F ⟨_, hz⟩ ∧
      F (A.val : A →+* Ω) = Q₁.eval θ / Q₂.eval θ := by
  obtain ⟨GA, hGA⟩ := exists_map_eq_of_coeff_mem A G hG
  obtain ⟨QA₁, hQA₁⟩ := exists_map_eq_of_coeff_mem A Q₁ h1
  obtain ⟨QA₂, hQA₂⟩ := exists_map_eq_of_coeff_mem A Q₂ h2
  let t₀ : A := ⟨θ₀, hθ₀⟩
  have hI : GA.eval t₀ ∈ HenselianRepresentation.idealNormLtOne A :=
    Ideal.subset_span (show ‖((GA.eval t₀ : A) : Ω)‖ < 1 by rw [coe_eval_eq_eval_map, hGA]; exact hGθ₀)
  have hJ : ∃ u : A, u * (derivative GA).eval t₀ - 1 ∈ HenselianRepresentation.idealNormLtOne A := by
    refine ⟨⟨_, hd⟩, ?_⟩
    have : (⟨_, hd⟩ : A) * (derivative GA).eval t₀ = 1 := Subtype.ext (by
      rw [Subalgebra.coe_mul, coe_eval_eq_eval_map, ← derivative_map, hGA]; exact inv_mul_cancel₀ hd1)
    rw [this, sub_self]; exact zero_mem _
  obtain ⟨yf, hyf, huniq⟩ := LocalHenselianPoint.exists_isHenselianFunctionWithResidue_henselRoot (Ω := Ω) GA t₀ hI hJ
  have hq2 : (⟨_, hq⟩ : A) * QA₂.eval t₀ - 1 ∈ HenselianRepresentation.idealNormLtOne A := by
    have : (⟨_, hq⟩ : A) * QA₂.eval t₀ = 1 := Subtype.ext (by
      rw [Subalgebra.coe_mul, coe_eval_eq_eval_map, hQA₂]; exact inv_mul_cancel₀ hq1)
    rw [this, sub_self]; exact zero_mem _
  have hF := Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_mul (isHenselianFunctionWithResidue_eval₂ hyf QA₁) (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_inv (isHenselianFunctionWithResidue_eval₂ hyf QA₂) hq2)
  refine ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem hF ?_, ?_⟩
  · have : QA₁.eval t₀ * (⟨_, hq⟩ : A) = ⟨_, hz⟩ := Subtype.ext (by
      rw [Subalgebra.coe_mul, coe_eval_eq_eval_map, hQA₁]; exact (div_eq_mul_inv _ _).symm)
    rw [this, sub_self]; exact zero_mem _
  · have hadm : Desingularization.HenselianFunctions.IsAdmissible (HenselianRepresentation.idealNormLtOne A) (A.val : A →+* Ω) := LocalHenselianPoint.isAdmissible_val hA
    have hy : yf (A.val : A →+* Ω) = θ := huniq _ hadm θ (by
      have := hGθ; rw [← hGA, eval_map] at this; exact this) hθ
    show QA₁.eval₂ _ (yf _) * (QA₂.eval₂ _ (yf _))⁻¹ = _
    rw [hy, ← hQA₁, ← hQA₂, eval_map, eval_map, div_eq_mul_inv]
    rfl

end HenselianRepresentableSubalgebra
open Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentableSubalgebra

theorem henselianFunctionOfMemHenselization {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [CompleteSpace Ω] : HenselianRepresentation.HenselianFunctionOfMemHenselization.{u} k Ω := by
  classical
  intro B hB z hz
  obtain ⟨G, θ₀, θ, -, hGc, hθ₀, hGθ, hG'θ, hθθ, hzc⟩ := hz
  obtain ⟨g, hg, s, hs, hs1, rfl⟩ := hzc
  obtain ⟨P₁, rfl⟩ := LocalHenselianPoint.exists_aeval_eq_of_mem_sup_adjoin B θ hg
  obtain ⟨P₂, rfl⟩ := LocalHenselianPoint.exists_aeval_eq_of_mem_sup_adjoin B θ hs
  let C := localizationAtCenterSubalgebra (normValuation Ω) B
  have hC : ∀ f ∈ C, ‖f‖ ≤ 1 := HenselianRepresentableSubalgebra.norm_le_one_of_mem_centerSubalgebra hB
  set Q₁ := P₁.map (algebraMap B Ω) with hQ₁
  set Q₂ := P₂.map (algebraMap B Ω) with hQ₂
  have e₁ : aeval θ P₁ = Q₁.eval θ := (eval_map_algebraMap P₁ θ).symm
  have e₂ : aeval θ P₂ = Q₂.eval θ := (eval_map_algebraMap P₂ θ).symm
  rw [e₁, e₂]
  rw [e₂] at hs1
  have hGC : ∀ n, G.coeff n ∈ C := hGc
  have hCoeffMemC : ∀ (P : Polynomial B) n, (P.map (algebraMap B Ω)).coeff n ∈ C := fun P n => by
    rw [coeff_map]; exact le_localizationAtCenterSubalgebra B (P.coeff n).2
  have hθ₀C : θ₀ ∈ C := hθ₀
  have hθ₀n : ‖θ₀‖ ≤ 1 := hC _ hθ₀C
  have hθ' : ‖θ - θ₀‖ < 1 := LocalHenselianPoint.normValuation_lt_one_iff.1 hθθ
  have hθn : ‖θ‖ ≤ 1 := LocalHenselianPoint.norm_le_one_of_norm_sub_lt_one hθ₀n hθ'
  have nG := norm_eval_sub_eval_lt_one G (fun n => hC _ (hGC n)) hθn hθ₀n hθ'
  have nD := norm_eval_sub_eval_lt_one (derivative G) (fun n => hC _ (derivative_coeff_mem C G hGC n)) hθn hθ₀n hθ'
  have n2 := norm_eval_sub_eval_lt_one Q₂ (fun n => hC _ (hCoeffMemC P₂ n)) hθn hθ₀n hθ'
  rw [hGθ, zero_sub, norm_neg] at nG
  have hD1 : ‖(derivative G).eval θ₀‖ = 1 :=
    LocalHenselianPoint.norm_eq_one_of_norm_sub_lt_one (LocalHenselianPoint.normValuation_eq_one_iff.1 hG'θ) (by rw [norm_sub_rev]; exact nD)
  have hq1 : ‖Q₂.eval θ₀‖ = 1 := LocalHenselianPoint.norm_eq_one_of_norm_sub_lt_one (LocalHenselianPoint.normValuation_eq_one_iff.1 hs1) (by rw [norm_sub_rev]; exact n2)
  have mG : G.eval θ₀ ∈ C := eval_mem_of_coeff_mem C G hGC hθ₀C
  have mD : (derivative G).eval θ₀ ∈ C := eval_mem_of_coeff_mem C _ (derivative_coeff_mem C G hGC) hθ₀C
  have m1 : Q₁.eval θ₀ ∈ C := eval_mem_of_coeff_mem C _ (hCoeffMemC P₁) hθ₀C
  have m2 : Q₂.eval θ₀ ∈ C := eval_mem_of_coeff_mem C _ (hCoeffMemC P₂) hθ₀C
  have m2i : (Q₂.eval θ₀)⁻¹ ∈ C := inv_mem_centerSubalgebra m2 hq1
  have mz : Q₁.eval θ₀ / Q₂.eval θ₀ ∈ C := by rw [div_eq_mul_inv]; exact mul_mem m1 m2i
  set z₀ := Q₁.eval θ₀ / Q₂.eval θ₀ with hz₀
  let U : Finset Ω := G.coeffs ∪ Q₁.coeffs ∪ Q₂.coeffs ∪
    {θ₀, G.eval θ₀, (derivative G).eval θ₀, Q₂.eval θ₀, z₀}
  have hkey : ∀ (A : Subalgebra k Ω) (_ : (↑U : Set Ω) ⊆ A) (hz : z₀ ∈ A), (∀ f ∈ A, ‖f‖ ≤ 1) →
      (∀ f ∈ U, ‖f‖ = 1 → f⁻¹ ∈ A) →
      ∃ F : (A →+* Ω) → Ω, Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (HenselianRepresentation.idealNormLtOne A) F ⟨z₀, hz⟩ ∧ F (A.val : A →+* Ω) = Q₁.eval θ / Q₂.eval θ := by
    intro A hUA hz hA hinv
    have hU : ∀ x ∈ U, x ∈ A := fun x hx => hUA hx
    exact exists_isHenselianFunctionWithResidue_div_eval_root A hA G Q₁ Q₂ θ₀ θ
      (coeff_mem_of_coeffs_mem A G fun c hc => hU c (by simp [U, hc]))
      (coeff_mem_of_coeffs_mem A Q₁ fun c hc => hU c (by simp [U, hc]))
      (coeff_mem_of_coeffs_mem A Q₂ fun c hc => hU c (by simp [U, hc]))
      (hU _ (by simp [U])) hGθ hθ' nG (hinv _ (by simp [U]) hD1)
      (norm_ne_zero_iff.1 (by rw [hD1]; exact one_ne_zero))
      (hinv _ (by simp [U]) hq1) (norm_ne_zero_iff.1 (by rw [hq1]; exact one_ne_zero)) hz
  have hUC : (↑U : Set Ω) ⊆ C := by
    intro x hx
    rw [Finset.mem_coe] at hx
    simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ((h | h) | h) | h | h | h | h | h
    · exact mem_of_mem_coeffs C G hGC x h
    · exact mem_of_mem_coeffs C Q₁ (hCoeffMemC P₁) x h
    · exact mem_of_mem_coeffs C Q₂ (hCoeffMemC P₂) x h
    · rw [h]; exact hθ₀C
    · rw [h]; exact mG
    · rw [h]; exact mD
    · rw [h]; exact m2
    · rw [h]; exact mz
  obtain ⟨F, hF, hFz⟩ := hkey C hUC mz hC (fun f hf h1 => inv_mem_centerSubalgebra (hUC hf) h1)
  have hb := (Desingularization.HenselianFunctions.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hF (C.val : C →+* Ω) (LocalHenselianPoint.isAdmissible_val hC)).1
  rw [hFz] at hb
  exact ⟨U, z₀, by simp [U], hUC, hb, hkey⟩

end Desingularization.SemistableReduction.EquivariantActions
