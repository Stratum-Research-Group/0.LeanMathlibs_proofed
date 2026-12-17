import Desingularization.LogResolution.StableChartRefinement.SupAdjoinEvaluation
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleCriteria
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

noncomputable def imageOnBase (Y : PushedValuation X) : K →ₐ[k] Ω := Y.Q.comp (IntermediateField.inclusion le_sup_left)

theorem apply_mem_adjoinTuple (i : Fin N) : a i ∈ adjoinTuple K a :=
  (le_sup_right : adjoin k (range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)

theorem isGaussTuple_imageOnBase (Y : PushedValuation X) (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1) :
    IsGaussTuple (normValuation Ω) (imageOnBase Y) a 1 := by
  have h := isGaussTuple_of_forall_mem (φ := imageOnBase Y) (M := Y.Q.fieldRange) (fun x => ⟨_, rfl⟩) hg1
  have h2 := isGaussTuple_comp_of_injective h (Fin.castAdd_injective N X.e)
  simp only [Function.comp_def, Fin.append_left] at h2
  exact h2

theorem exists_algHom_adjoinTuple_extending_imageOnBase (Y : PushedValuation X) (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) :
    ∃ Qa : adjoinTuple K a →ₐ[k] Ω, (∀ f : K, Qa (IntermediateField.inclusion le_sup_left f) = imageOnBase Y f) ∧
      (∀ i, Qa ⟨a i, apply_mem_adjoinTuple i⟩ = a i) ∧
      ∀ q : MvPolynomial (Fin N) K, Qa (evalTupleHom le_sup_left apply_mem_adjoinTuple q) = eval₂ (imageOnBase Y : K →+* Ω) a q :=
  exists_algHom_extension_of_isGaussTuple le_sup_left apply_mem_adjoinTuple le_rfl (fun _ => zero_lt_one) hga (isGaussTuple_imageOnBase Y hg1)

theorem norm_imageOnBase_of_mem_thirdChart (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) (f : K) (hf : (f : Ω) ∈ X.C₃.R) :
    ‖imageOnBase Y f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖imageOnBase Y f‖ < 1) ∧ ‖imageOnBase Y f - f‖ < 1 :=
  hY.1 (IntermediateField.inclusion le_sup_left f) hf

theorem secondChart_centerRing_le_thirdChart (X : ChartTower p K a FF ℓA) : X.C₂.R ≤ X.C₃.R := (X.h₃ true).le.1.1

theorem norm_algHom_of_mem_secondChart_sup_adjoin (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) (Qa : adjoinTuple K a →ₐ[k] Ω)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (evalTupleHom le_sup_left apply_mem_adjoinTuple q) = eval₂ (imageOnBase Y : K →+* Ω) a q)
    (g : adjoinTuple K a) (hg : (g : Ω) ∈ X.C₂.R ⊔ Algebra.adjoin k (range a)) :
    ‖Qa g‖ ≤ 1 ∧ (‖(g : Ω)‖ < 1 → ‖Qa g‖ < 1) ∧ (‖(g : Ω)‖ = 1 → ‖Qa g‖ = 1) := by
  obtain ⟨q, hq, hgq⟩ := exists_mvPolynomial_eval₂_eq_of_mem_sup_adjoin X.C₂ a hg
  have hg' : g = evalTupleHom le_sup_left apply_mem_adjoinTuple q := Subtype.ext (by rw [coe_evalTupleHom, hgq])
  have ha1 : ∀ i, ‖a i‖ ≤ 1 := fun i => ((norm_eq_and_le_of_isGaussTuple hga).1 i).le
  have hc := fun d => norm_imageOnBase_of_mem_thirdChart Y hY (q.coeff d) (secondChart_centerRing_le_thirdChart X (hq d))
  have hGK := (norm_eq_and_le_of_isGaussTuple hga).2 q
  have hGQ := (norm_eq_and_le_of_isGaussTuple (isGaussTuple_imageOnBase Y hg1)).2 q
  have hmon : ∀ d : Fin N →₀ ℕ, ‖∏ i, a i ^ d i‖ = 1 := fun d => by
    rw [norm_prod]; exact Finset.prod_eq_one fun i _ => by rw [norm_pow, (norm_eq_and_le_of_isGaussTuple hga).1 i]; simp
  rw [hg', hQa]
  have hgv : ((evalTupleHom le_sup_left apply_mem_adjoinTuple q : adjoinTuple K a) : Ω) = eval₂ (K.val : K →+* Ω) a q := by
    rw [coe_evalTupleHom]
  rw [hgv]
  refine ⟨norm_eval₂_le_one _ ha1 q fun d => (hc d).1, fun hlt => ?_, fun h1 => ?_⟩
  · refine norm_eval₂_lt_one _ ha1 q fun d => (hc d).2.1 ?_
    have h3 := hGK d
    rw [hmon, mul_one] at h3
    exact lt_of_le_of_lt h3 hlt
  · refine le_antisymm (norm_eval₂_le_one _ ha1 q fun d => (hc d).1) ?_
    by_contra hcon
    push Not at hcon
    have hex : ∃ d, ‖((q.coeff d : K) : Ω)‖ = 1 := by
      by_contra hno
      push Not at hno
      have hlt : ∀ d, ‖K.val (q.coeff d)‖ < 1 := fun d => by
        have h2 := hGK d
        rw [hmon, mul_one] at h2
        exact lt_of_le_of_ne (h2.trans h1.le) (hno d)
      have h4 := norm_eval₂_lt_one K.val ha1 q hlt
      rw [h1] at h4
      exact lt_irrefl _ h4
    obtain ⟨d, hd⟩ := hex
    have hQd : ‖imageOnBase Y (q.coeff d)‖ = 1 := by
      rw [← hd]; exact norm_eq_of_norm_sub_lt (by rw [hd]; exact (hc d).2.2)
    have h5 := hGQ d
    rw [hmon, mul_one, hQd] at h5
    exact absurd h5 (not_le.2 hcon)

end
end Desingularization.LogResolution.PushedBall.PushedFamilies
