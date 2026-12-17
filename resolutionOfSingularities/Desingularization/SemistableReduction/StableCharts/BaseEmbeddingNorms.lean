import Desingularization.SemistableReduction.StableCharts.NearExtensionGaussTuple
import Desingularization.SemistableReduction.StableCharts.ThetaPush
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.ThetaPushExtension
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend Desingularization.SemistableReduction.EquivariantActions.ShiftAction

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem baseEmbedding_apply (Y : PushedEmbedding X) (f : K) : baseEmbedding Y f = Y.Q (IntermediateField.inclusion le_sup_left f) := rfl

theorem norm_baseEmbedding_eq_one_of_mem_thirdChart (Y : PushedEmbedding X) (hF : PushedEmbeddingSpec Y) (f : K) (hf : (f : Ω) ∈ X.C₃.R) (h1 : ‖(f : Ω)‖ = 1) :
    ‖baseEmbedding Y f‖ = 1 := by
  have h := (hF.1 (IntermediateField.inclusion le_sup_left f) hf).2.2
  rw [← h1]
  exact norm_eq_of_norm_sub_lt (by rw [h1]; exact h)

theorem norm_baseEmbedding_of_isMonomial (Y : PushedEmbedding X) (hF : PushedEmbeddingSpec Y) (C : MonomialChart (normValuation Ω) K) (hC : C.R ≤ X.C₃.R)
    (hx : ∀ i, ‖baseEmbedding Y ⟨C.x i, C.mem_field_of_mem_localRing (C.x_mem i).1⟩‖ = ‖C.x i‖) (ψ : K) (hψ : C.IsMonomial (ψ : Ω)) :
    ‖baseEmbedding Y ψ‖ = ‖(ψ : Ω)‖ := by
  obtain ⟨e, he, he1, a, hψa⟩ := hψ
  have heK : e ∈ K := C.mem_field_of_mem_localRing he
  have e' : ψ = ⟨e, heK⟩ * ∏ i, (⟨C.x i, C.mem_field_of_mem_localRing (C.x_mem i).1⟩ : K) ^ a i := by
    apply Subtype.ext
    rw [hψa, IntermediateField.coe_mul, IntermediateField.coe_prod]
    congr 1
  have he1' : ‖e‖ = 1 := by
    rw [normValuation_apply] at he1
    simpa using congrArg NNReal.toReal he1
  rw [e', map_mul, map_prod, norm_mul, norm_prod]
  simp only [map_zpow₀, norm_zpow, hx]
  rw [norm_baseEmbedding_eq_one_of_mem_thirdChart Y hF ⟨e, heK⟩ (hC he) he1', ← e', hψa, norm_mul, he1', norm_prod]
  simp [norm_zpow]

theorem secondChart_localRing_le_thirdChart (X : ChartTowerData p K a FF ℓA) : X.C₂.R ≤ X.C₃.R := (X.h₃ true).le.1.1

theorem norm_baseEmbedding_secondNormalizer (Y : PushedEmbedding X) (hF : PushedEmbeddingSpec Y) : ‖baseEmbedding Y X.ν₂‖ = ‖((X.ν₂ : K) : Ω)‖ := by
  have hx3 : ∀ i, ‖baseEmbedding Y ⟨X.C₃.x i, X.C₃.mem_field_of_mem_localRing (X.C₃.x_mem i).1⟩‖ = ‖X.C₃.x i‖ := fun i =>
    hF.2.1 i _ rfl
  have hx2 : ∀ i, ‖baseEmbedding Y ⟨X.C₂.x i, X.C₂.mem_field_of_mem_localRing (X.C₂.x_mem i).1⟩‖ = ‖X.C₂.x i‖ := fun i =>
    norm_baseEmbedding_of_isMonomial Y hF X.C₃ le_rfl hx3 _ ((X.h₃ true).le.2 i)
  exact norm_baseEmbedding_of_isMonomial Y hF X.C₂ (secondChart_localRing_le_thirdChart X) hx2 (X.ν₂ : K) (X.h₂ true).mono

theorem norm_secondNormalizer_lt_parameterNorm (Y : PushedEmbedding X) : ‖((X.ν₂ : K) : Ω)‖ < Y.ru := by
  have hν : ‖((X.ν₂ : K) : Ω)‖₊ < Y.ru := by
    have h1 := X.ν_le.1
    have h2 := Y.ru_gt
    by_contra hcon
    push Not at hcon
    have h3 : X.ρ * Y.ru ≤ X.ρ * ‖((X.ν₂ : K) : Ω)‖₊ := mul_le_mul_of_nonneg_left hcon X.ρ.2
    exact absurd (lt_of_lt_of_le h2 (h3.trans h1)) (lt_irrefl _)
  exact_mod_cast hν

theorem isAdmissible_evalPoint_restrictPoint (Y : PushedEmbedding X) (hF : PushedEmbeddingSpec Y) (P : K →ₐ[k] Ω) (hP : ∀ f, ‖P f‖ = ‖baseEmbedding Y f‖)
    (x : Fin X.e → Ω) (hx : ∀ i, ‖x i‖ ≤ 1) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₂) X.e)
      (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (chartSubring X.C₂)) fun i => restrictPoint P (chartSubring X.C₂) X.ν₂ * (x i / Y.u)) := by
  set π := restrictPoint P (chartSubring X.C₂)
  have hπv : ∀ r : chartSubring X.C₂, π r = P (r : K) := fun _ => rfl
  have hR : ∀ r : chartSubring X.C₂, ‖π r‖ ≤ 1 ∧ (‖((r : K) : Ω)‖ < 1 → ‖π r‖ < 1) := by
    intro r
    rw [hπv, hP]
    have h := hF.1 (IntermediateField.inclusion le_sup_left (r : K)) (secondChart_localRing_le_thirdChart X r.2)
    exact ⟨h.1, h.2.1⟩
  have hru : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
  have hu : ‖Y.u‖ = Y.ru := by
    have h := Y.gauss.1 (Fin.castAdd _ 0)
    rw [Fin.append_left, Fin.append_left, normValuation_apply] at h
    simpa using congrArg NNReal.toReal h
  have hσ : ∀ i, ‖π X.ν₂ * (x i / Y.u)‖ ≤ 1 := by
    intro i
    rw [norm_mul, norm_div, hπv, hP, norm_baseEmbedding_secondNormalizer Y hF, hu]
    have h1 := norm_secondNormalizer_lt_parameterNorm Y
    calc ‖((X.ν₂ : K) : Ω)‖ * (‖x i‖ / Y.ru) ≤ Y.ru * (1 / Y.ru) := by
          gcongr
          · exact hx i
      _ = 1 := by field_simp
  set σ : Fin X.e → Ω := fun i => π X.ν₂ * (x i / Y.u)
  have hle : ∀ q : MvPolynomial (Fin X.e) (chartSubring X.C₂), ‖Desingularization.HenselianFunctions.evalPoint π σ q‖ ≤ 1 := by
    intro q
    show ‖eval₂ π σ q‖ ≤ 1
    rw [eval₂_eq']
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun d _ => ?_
    rw [norm_mul, norm_prod]
    refine mul_le_one₀ (hR _).1 (Finset.prod_nonneg fun _ _ => norm_nonneg _) ?_
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hσ i)
  refine ⟨hle, fun q hq => ?_⟩
  induction hq using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r, hr, rfl⟩ := hz
    show ‖eval₂ π σ (C r)‖ < 1
    rw [eval₂_C]
    refine (hR r).2 ?_
    have h := NNReal.coe_lt_coe.2 hr
    simpa [Desingularization.restrict, normValuation, NormedField.valuation_apply] using h
  | zero => simp
  | add x y _ _ hx hy =>
    rw [RingHom.map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  | smul x y _ hy =>
    rw [smul_eq_mul, map_mul, norm_mul]
    calc ‖Desingularization.HenselianFunctions.evalPoint π σ x‖ * ‖Desingularization.HenselianFunctions.evalPoint π σ y‖ ≤ 1 * ‖Desingularization.HenselianFunctions.evalPoint π σ y‖ :=
          mul_le_mul_of_nonneg_right (hle x) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hy

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.ThetaPushExtension
