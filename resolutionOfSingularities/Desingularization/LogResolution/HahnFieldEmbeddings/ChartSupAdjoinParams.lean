import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.HahnFieldEmbeddings.LocalizationAtNormOne
import Desingularization.LogResolution.StableChartRefinement.GaussStableMaps
import Desingularization.LogResolution.StableChartRefinement.BallPointLevels
import Desingularization.LogResolution.StableChartRefinement.RingOfFractionsIdentityPrinciple
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

abbrev chartSupAdjoinParams (Z : GaussExtension Y) : Subalgebra k Ω := Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c))

theorem chart_le_chartSupAdjoinParams (Z : GaussExtension Y) : Z.R₁.R ≤ chartSupAdjoinParams Z := le_sup_left

theorem append_mem_chartSupAdjoinParams (Z : GaussExtension Y) (i : Fin (N + X.e)) : Fin.append a Y.c i ∈ chartSupAdjoinParams Z :=
  (le_sup_right : Algebra.adjoin k _ ≤ chartSupAdjoinParams Z) (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem mem_fieldRange_extendedPoint_of_mem_chart (Z : GaussExtension Y) : ∀ f ∈ Z.R₁.R, f ∈ Z.Qb.fieldRange := fun _ hf => MonomialElements.mem_of_mem_centerRing Z.R₁ hf

def pointOnChartSup (Z : GaussExtension Y) (P : Z.R₁.R →ₐ[k] Ω) (v : Fin (N + X.e) → Ω) : chartSupAdjoinParams Z →ₐ[k] Ω :=
  MonomialElements.pointOnAdjoin Z.R₁.R (mem_fieldRange_extendedPoint_of_mem_chart Z) (isGaussTuple_append_of_gaussExtension Z) P v

variable {Z : GaussExtension Y}

theorem pointOnChartSup_apply_of_mem_chart (P : Z.R₁.R →ₐ[k] Ω) (v : Fin (N + X.e) → Ω) (f : chartSupAdjoinParams Z) (hf : (f : Ω) ∈ Z.R₁.R) :
    pointOnChartSup Z P v f = P ⟨f, hf⟩ := by
  have e := MonomialElements.pointOnAdjoin_eq_eval₂ Z.R₁.R (mem_fieldRange_extendedPoint_of_mem_chart Z) (isGaussTuple_append_of_gaussExtension Z) P v f (MvPolynomial.C ⟨f, hf⟩) (by simp [MonomialElements.evalAt_apply])
  rw [eval₂_C] at e
  exact e

theorem pointOnChartSup_apply_param (P : Z.R₁.R →ₐ[k] Ω) (v : Fin (N + X.e) → Ω) (i : Fin (N + X.e)) (f : chartSupAdjoinParams Z)
    (hf : (f : Ω) = Fin.append a Y.c i) : pointOnChartSup Z P v f = v i := by
  have e := MonomialElements.pointOnAdjoin_eq_eval₂ Z.R₁.R (mem_fieldRange_extendedPoint_of_mem_chart Z) (isGaussTuple_append_of_gaussExtension Z) P v f (MvPolynomial.X i) (by simp [MonomialElements.evalAt_apply, hf])
  rw [eval₂_X] at e
  exact e

theorem norm_le_one_of_mem_chartSupAdjoinParams (f : chartSupAdjoinParams Z) : ‖(f : Ω)‖ ≤ 1 := SecondChartExtension.norm_le_one_of_mem_sup_adjoin Z.R₁ (isGaussTuple_append_of_gaussExtension Z) f.2

theorem pointOnChartSup_eq_eval₂ (P : Z.R₁.R →ₐ[k] Ω) (v : Fin (N + X.e) → Ω) (f : chartSupAdjoinParams Z) (Pg : MvPolynomial (Fin (N + X.e)) Z.R₁.R)
    (hPg : (f : Ω) = eval₂ (Z.R₁.R.val : Z.R₁.R →+* Ω) (Fin.append a Y.c) Pg) :
    pointOnChartSup Z P v f = eval₂ (P : Z.R₁.R →+* Ω) v Pg :=
  MonomialElements.pointOnAdjoin_eq_eval₂ Z.R₁.R (mem_fieldRange_extendedPoint_of_mem_chart Z) (isGaussTuple_append_of_gaussExtension Z) P v f Pg hPg

theorem norm_pointOnChartSup_le_one_and_lt_one (P : Z.R₁.R →ₐ[k] Ω) (hP : ∀ f : Z.R₁.R, ‖P f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖P f‖ < 1))
    (v : Fin (N + X.e) → Ω) (hv : ∀ i, ‖v i‖ ≤ 1) (f : chartSupAdjoinParams Z) :
    ‖pointOnChartSup Z P v f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖pointOnChartSup Z P v f‖ < 1) := by
  obtain ⟨Pg, hPg⟩ := MonomialElements.exists_eval₂_eq_of_mem_sup_adjoin Z.R₁.R (Fin.append a Y.c) f.2
  rw [pointOnChartSup_eq_eval₂ P v f Pg hPg, eval₂_eq']
  have hvp : ∀ d : Fin (N + X.e) →₀ ℕ, ‖∏ i, v i ^ d i‖ ≤ 1 := fun d => by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun l _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hv l))
  refine ⟨SecondChartExtension.norm_sum_le_one _ _ fun d _ => ?_, fun hf => MonomialElements.norm_sum_lt_one _ _ fun d _ => ?_⟩
  · rw [norm_mul]; exact mul_le_one₀ (hP _).1 (norm_nonneg _) (hvp d)
  · have hc : ‖((Pg.coeff d : Z.R₁.R) : Ω)‖ < 1 := by
      have h := MonomialElements.nnnorm_coeff_le_of_isGaussTuple Z.R₁.R (mem_fieldRange_extendedPoint_of_mem_chart Z) (isGaussTuple_append_of_gaussExtension Z) Pg d
      rw [← hPg] at h
      have h' : ‖((Pg.coeff d : Z.R₁.R) : Ω)‖ ≤ ‖(f : Ω)‖ := by exact_mod_cast h
      exact h'.trans_lt hf
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hvp d)) ((hP _).2 hc)

theorem norm_sub_pointOnChartSup_lt_one (P P₀ : Z.R₁.R →ₐ[k] Ω) (hP₀ : ∀ f, ‖P₀ f‖ ≤ 1) (hPNear : ∀ f, ‖P f - P₀ f‖ < 1)
    (v v₀ : Fin (N + X.e) → Ω) (hv : ∀ i, ‖v i‖ ≤ 1) (hv₀ : ∀ i, ‖v₀ i‖ ≤ 1) (hvv : ∀ i, ‖v i - v₀ i‖ < 1)
    (f : chartSupAdjoinParams Z) : ‖pointOnChartSup Z P v f - pointOnChartSup Z P₀ v₀ f‖ < 1 := by
  obtain ⟨Pg, hPg⟩ := MonomialElements.exists_eval₂_eq_of_mem_sup_adjoin Z.R₁.R (Fin.append a Y.c) f.2
  rw [pointOnChartSup_eq_eval₂ P v f Pg hPg, pointOnChartSup_eq_eval₂ P₀ v₀ f Pg hPg]
  exact norm_eval₂_sub_eval₂_lt_one (P : Z.R₁.R →+* Ω) (P₀ : Z.R₁.R →+* Ω) v v₀ hPNear hP₀ hv hv₀ hvv Pg

theorem hasIdentityPrinciple_localizationAtNormOne [CompleteSpace Ω] [IsAlgClosed Ω] (σ₀ : chartSupAdjoinParams Z →ₐ[k] Ω) (h1 : ∀ f ∈ localizationAtNormOne (chartSupAdjoinParams Z) σ₀, ‖f‖ ≤ 1) :
    HasIdentityPrinciple Y.pushedGround (localizationAtNormOne (chartSupAdjoinParams Z) σ₀) := by
  obtain ⟨p, _, _, hk⟩ := LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  haveI : IsNoetherianRing Z.R₁.R := Z.R₁.isNoetherianRing_centerRing hk
  haveI : IsNoetherianRing (chartSupAdjoinParams Z) := LocalHenselizationNorms.isNoetherianRing_sup_adjoin _
  exact LocalHenselizationNorms.hasIdentityPrinciple_of_isRingOfFractionsIn Z.R₁ Z.chart_isCenterOfFiniteType Z.isFull_extendedPoint_fieldRange (isGaussTuple_append_of_gaussExtension Z) _ le_localizationAtNormOne_and_exists_mul_mem h1 isNoetherianRing_localizationAtNormOne

end
end Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne
