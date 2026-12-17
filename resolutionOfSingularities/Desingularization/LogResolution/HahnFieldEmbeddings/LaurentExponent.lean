import Desingularization.LogResolution.HahnFieldEmbeddings.GaussVariableAdjoin
import Desingularization.LogResolution.AdjoinedVariables.GaussNormSeries
import Desingularization.LogResolution.AdjoinedVariables.GaussTupleVariables
import Desingularization.LogResolution.AdjoinedVariables.GaussVariablesRatios
import Desingularization.LogResolution.HahnFieldEmbeddings.SurfaceSubstitution
import Desingularization.LogResolution.StableChartRefinement.AdjoinVariables
import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
import Desingularization.LogResolution.ValuationCharts.LogValues
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTuple
import Desingularization.LogResolution.StableChartRefinement.ChartDynamics
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleAppend
import Desingularization.LogResolution.StableChartRefinement.MonomialElements
import Desingularization.LogResolution.StableChartRefinement.ChartAtlasPoints
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.HenselianFunctions.TranslationDynamics
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
import Desingularization.HenselianFunctions.HenselianFunction
import Desingularization.HenselianFunctions.HenselSystemConditions
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.HenselianFunctions.HenselianFunctionRingOps
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionComp
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.CompletionExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PresentationExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitFunctionClosure
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpPresentation
import Desingularization.LogResolution.ThickLocalUniformization.SharpClosureValueDefs
import Desingularization.LogResolution.ThickLocalUniformization.PowerSeriesTailBound
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.Overconvergence
import Desingularization.LogResolution.AdjoinedVariables.GaussTupleNorms
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.PushedPoint Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.AdditiveActions.GaussSeries Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

noncomputable def gaussVarRatio (Z : GaussExtension Y) (j : Fin Z.m) : Ω := Z.b j / Y.u

theorem secondPointMapAtIdentity_constantsAtRatio (Z : GaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) :
    secondPointMapAtIdentity Y (constantsAtRatio Z j c) = X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₂)) fun i => Polynomial.aeval (gaussVarRatio Z j) (c i) * secondScaleRatio Y) := by
  have e : (fun i => ((X.ν₂ : K) : Ω) * (constantsAtRatio Z j c i / Y.u)) = fun i => Polynomial.aeval (gaussVarRatio Z j) (c i) * secondScaleRatio Y := by
    funext i; simp only [constantsAtRatio, gaussVarRatio, secondScaleRatio]; ring
  simp only [secondPointMapAtIdentity]
  rw [e]

theorem variables_zero (Z : GaussExtension Y) : allGaussVars Z 0 = Y.u := rfl

theorem variables_succ (Z : GaussExtension Y) (j : Fin Z.m) : allGaussVars Z j.succ = Z.b j := rfl

theorem variables_ne_zero (Z : GaussExtension Y) (l : Fin (Z.m + 1)) : allGaussVars Z l ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) l
  · exact gaussVariable_ne_zero Y
  · intro h
    have := (norm_eq_and_le_of_isGaussTuple (Desingularization.LogResolution.PushedBall.ChartDynamics.isGaussTuple_variables Z)).1 j.succ
    rw [h, norm_zero] at this
    have h2 : (0 : ℝ) < ((Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) j.succ : ℝ) := by
      simp only [Fin.cons_succ]; exact_mod_cast (Z.r_mem j).1
    linarith

theorem cons_gaussRadius_gaussRadii_pos (Z : GaussExtension Y) (l : Fin (Z.m + 1)) : 0 < (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) l := by
  refine Fin.cases ?_ (fun j => ?_) l
  · simpa using Y.ru_pos
  · simpa using (Z.r_mem j).1

def laurentExponent (Z : GaussExtension Y) (j : Fin Z.m) (d : Fin (Z.m + 1) →₀ ℕ) (n w : ℕ) : Fin (Z.m + 1) → ℤ :=
  fun l => (d l : ℤ) - (if l = 0 then ((n + w : ℕ) : ℤ) else 0) + (if l = j.succ then (w : ℤ) else 0)

theorem laurentExponent_zero (Z : GaussExtension Y) (j : Fin Z.m) (d : Fin (Z.m + 1) →₀ ℕ) (n w : ℕ) :
    laurentExponent Z j d n w 0 = (d 0 : ℤ) - ((n + w : ℕ) : ℤ) := by
  simp [laurentExponent, (Fin.succ_ne_zero j).symm]

theorem laurentExponent_succ (Z : GaussExtension Y) (j : Fin Z.m) (d : Fin (Z.m + 1) →₀ ℕ) (n w : ℕ) :
    laurentExponent Z j d n w j.succ = (d j.succ : ℤ) + w := by
  simp [laurentExponent, Fin.succ_ne_zero j]

theorem laurentExponent_of_ne (Z : GaussExtension Y) (j : Fin Z.m) (d : Fin (Z.m + 1) →₀ ℕ) (n w : ℕ) (l : Fin (Z.m + 1))
    (h0 : l ≠ 0) (hj : l ≠ j.succ) : laurentExponent Z j d n w l = d l := by
  simp [laurentExponent, h0, hj]

theorem laurentMonomial_single {M : ℕ} (x : Fin M → Ω) (l₀ : Fin M) (z : ℤ) :
    Desingularization.LogResolution.AdditiveActions.GaussSeries.laurentMonomial x (fun l => if l = l₀ then z else 0) = x l₀ ^ z := by
  rw [Desingularization.LogResolution.AdditiveActions.GaussSeries.laurentMonomial, Finset.prod_eq_single l₀]
  · simp
  · intro l _ hl; simp [hl]
  · intro h; exact absurd (Finset.mem_univ l₀) h

theorem secondScale_pow_mul_laurentMonomial_laurentExponent (Z : GaussExtension Y) (j : Fin Z.m) (d : Fin (Z.m + 1) →₀ ℕ) (n w : ℕ) :
    ((X.ν₂ : K) : Ω) ^ n * Desingularization.LogResolution.AdditiveActions.GaussSeries.laurentMonomial (allGaussVars Z) (laurentExponent Z j d n w) = secondScaleRatio Y ^ n * gaussVarRatio Z j ^ w * ∏ l, allGaussVars Z l ^ d l := by
  have hx := variables_ne_zero Z
  have e : laurentExponent Z j d n w = (fun l => (d l : ℤ)) + (fun l => if l = 0 then -((n + w : ℕ) : ℤ) else 0) +
      (fun l => if l = j.succ then (w : ℤ) else 0) := by
    funext l; simp only [laurentExponent, Pi.add_apply]; split_ifs <;> ring
  rw [e, Desingularization.LogResolution.AdditiveActions.GaussSeries.laurentMonomial_add hx, Desingularization.LogResolution.AdditiveActions.GaussSeries.laurentMonomial_add hx, laurentMonomial_natCast, laurentMonomial_single, laurentMonomial_single, variables_zero, variables_succ, zpow_neg,
    zpow_natCast, zpow_natCast]
  have hu := gaussVariable_ne_zero Y
  simp only [secondScaleRatio, gaussVarRatio, div_pow]
  field_simp
  ring

theorem prod_pow_fin_two (t ω : Ω) (g : Fin 2 →₀ ℕ) : ∏ i, ![t, ω] i ^ g i = t ^ g 0 * ω ^ g 1 := by
  rw [Fin.prod_univ_two]; rfl

theorem finsupp_fin_two_ext {g g' : Fin 2 →₀ ℕ} (h0 : g 0 = g' 0) (h1 : g 1 = g' 1) : g = g' :=
  Finsupp.ext fun i => by fin_cases i; exacts [h0, h1]

theorem exists_hasSum_secondPointMapAtIdentity [CompleteSpace Ω] [IsAlgClosed Ω] (hL : HenselianFunctionValuesMemHenselization k Ω) (hk : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k) (b : centerSubring X.C₁) :
    ∃ γ : (Fin 2 →₀ ℕ) → Ω, (∀ g, γ g ∈ closure (K : Set Ω)) ∧ Tendsto γ cofinite (𝓝 0) ∧
      HasSum (fun g => γ g * (secondScaleRatio Y ^ g 0 * gaussVarRatio Z j ^ g 1)) (secondPointMapAtIdentity Y (constantsAtRatio Z j c) b) ∧
      γ 0 = X.Θ.act K.val 0 (b : K) ∧ ∀ g : Fin 2 →₀ ℕ, g 0 = 0 → g 1 ≠ 0 → γ g = 0 := by
  classical
  obtain ⟨γ, hγcl, hγt, hγs⟩ := exists_hasSum_secondPointMap_polynomialPoint hL X c b
  have hω : ‖gaussVarRatio Z j‖ = 1 := norm_gaussVars_div_eq_one Z hj
  have hzero : ∀ ω' : Ω, ‖ω'‖ ≤ 1 →
      HasSum (fun g => γ g * ∏ i, ![0, ω'] i ^ g i) (X.Θ.act K.val 0 (b : K)) := fun ω' h1 => by
    have h := hγs 0 ω' (by simp) h1
    have e0 : (fun i => Polynomial.aeval ω' (c i) * (0 : Ω)) = (0 : Fin X.e → Ω) := by funext; simp
    rw [e0, secondPointMap_evalPoint_zero] at h
    exact h
  have hγ0 : γ 0 = X.Θ.act K.val 0 (b : K) := by
    have h00 : HasSum (fun g => γ g * ∏ i, ![(0 : Ω), 0] i ^ g i) (γ 0) := by
      convert hasSum_single (f := fun g => γ g * ∏ i, ![(0 : Ω), 0] i ^ g i) 0 (fun g hg => by
        rw [prod_pow_fin_two]
        by_cases h0 : g 0 = 0
        · have h1 : g 1 ≠ 0 := fun h1 => hg (finsupp_fin_two_ext (by simpa using h0) (by simpa using h1))
          simp [zero_pow h1]
        · simp [zero_pow h0]) using 1
      simp
    exact h00.unique (hzero 0 (by simp))
  refine ⟨γ, hγcl, hγt, ?_, hγ0, fun g₀ hg₀0 hg₀1 => ?_⟩
  · rw [secondPointMapAtIdentity_constantsAtRatio]
    have h := hγs _ _ (norm_secondScaleRatio_le_one Y) hω.le
    have e : (fun g => γ g * ∏ i, ![secondScaleRatio Y, gaussVarRatio Z j] i ^ g i) = fun g => γ g * (secondScaleRatio Y ^ g 0 * gaussVarRatio Z j ^ g 1) :=
      funext fun g => by rw [prod_pow_fin_two]
    rw [e] at h; exact h
  have hx := variables_ne_zero Z
  let cc : Unit → (Fin 2 →₀ ℕ) → Ω := fun _ g => if g 0 = 0 ∧ g 1 ≠ 0 then γ g else 0
  let ee : Unit → (Fin 2 →₀ ℕ) → Fin (Z.m + 1) → ℤ := fun _ g => laurentExponent Z j 0 0 (g 1)
  have hmono : ∀ g : Fin 2 →₀ ℕ, Desingularization.LogResolution.AdditiveActions.GaussSeries.laurentMonomial (allGaussVars Z) (laurentExponent Z j 0 0 (g 1)) = gaussVarRatio Z j ^ g 1 := fun g => by
    have := secondScale_pow_mul_laurentMonomial_laurentExponent Z j 0 0 (g 1)
    simpa using this
  have hterm : ∀ g, cc () g * Desingularization.LogResolution.AdditiveActions.GaussSeries.laurentMonomial (allGaussVars Z) (ee () g) =
      γ g * ∏ i, ![0, gaussVarRatio Z j] i ^ g i - (if g = 0 then γ 0 else 0) := fun g => by
    simp only [cc, ee, hmono, prod_pow_fin_two]
    by_cases h0 : g 0 = 0
    · by_cases h1 : g 1 = 0
      · have : g = 0 := finsupp_fin_two_ext (by simpa using h0) (by simpa using h1)
        subst this; simp
      · have hg : g ≠ 0 := fun h => h1 (by rw [h]; rfl)
        simp [h0, h1, hg]
    · have hg : g ≠ 0 := fun h => h0 (by rw [h]; rfl)
      simp [h0, hg, zero_pow h0]
  have hs : ∀ _u : Unit, HasSum (fun g => cc () g * Desingularization.LogResolution.AdditiveActions.GaussSeries.laurentMonomial (allGaussVars Z) (ee () g)) 0 := fun _ => by
    have h := (hzero (gaussVarRatio Z j) hω.le).sub (hasSum_ite_eq (0 : Fin 2 →₀ ℕ) (γ 0))
    rw [show X.Θ.act K.val 0 (b : K) - γ 0 = 0 by rw [hγ0, sub_self]] at h
    have e : (fun g => cc () g * Desingularization.LogResolution.AdditiveActions.GaussSeries.laurentMonomial (allGaussVars Z) (ee () g)) =
        fun g => γ g * ∏ i, ![0, gaussVarRatio Z j] i ^ g i - (if g = 0 then γ 0 else 0) := funext hterm
    rw [e]; exact h
  have ht : ∀ _u : Unit, Tendsto (fun g => cc () g * Desingularization.LogResolution.AdditiveActions.GaussSeries.laurentMonomial (allGaussVars Z) (ee () g)) cofinite (𝓝 0) := fun _ => by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 hγt)
    simp only [cc, ee, hmono, norm_mul, norm_pow, hω, one_pow, mul_one]
    split_ifs <;> simp
  have hc : ∀ u g, cc u g ∈ closure (K : Set Ω) := fun _ g => by
    simp only [cc]; split_ifs
    · exact hγcl g
    · exact subset_closure K.zero_mem
  have hu : ∀ u g, ee u g = ee () g₀ → (u, g) ≠ ((), g₀) → cc u g = 0 := by
    intro _ g he hne
    have h1 := congrFun he j.succ
    simp only [ee, laurentExponent_succ] at h1
    simp only [cc]
    split_ifs with h
    · exact absurd (by rw [finsupp_fin_two_ext (h.1.trans hg₀0.symm) (by simpa using h1)]) hne
    · rfl
  have key := norm_term_le_norm_sum_of_hasSum (Desingularization.LogResolution.PushedBall.ChartDynamics.isGaussTuple_variables Z) (cons_gaussRadius_gaussRadii_pos Z) cc ee hc ht (fun _ => 0) hs () g₀ hu
  simp only [Finset.sum_const_zero, norm_zero] at key
  have h2 : cc () g₀ * Desingularization.LogResolution.AdditiveActions.GaussSeries.laurentMonomial (allGaussVars Z) (ee () g₀) = 0 := norm_le_zero_iff.1 key
  simp only [cc, ee, hmono, if_pos (And.intro hg₀0 hg₀1)] at h2
  exact (mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ (by rw [← norm_ne_zero_iff, hω]; exact one_ne_zero))

theorem sum_secondPointMapAtIdentity_mul_monomial_ne_zero [CompleteSpace Ω] [IsAlgClosed Ω] (hL : HenselianFunctionValuesMemHenselization k Ω) (hk : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (F : Finset (Fin (Z.m + 1) →₀ ℕ)) (β : (Fin (Z.m + 1) →₀ ℕ) → centerSubring X.C₁) (d₀ : Fin (Z.m + 1) →₀ ℕ)
    (hd₀ : d₀ ∈ F) (hβ0 : β d₀ ≠ 0)
    (hmax : ∀ d ∈ F, β d ≠ 0 → d 0 + d j.succ ≤ d₀ 0 + d₀ j.succ) :
    ∑ d ∈ F, secondPointMapAtIdentity Y (constantsAtRatio Z j c) (β d) * ∏ l, allGaussVars Z l ^ d l ≠ 0 := by
  classical
  choose γ hγcl hγt hγs hγ0 hγz using fun d => exists_hasSum_secondPointMapAtIdentity hL hk Z hj c (β d)
  have hx := variables_ne_zero Z
  have hω : ‖gaussVarRatio Z j‖ = 1 := norm_gaussVars_div_eq_one Z hj
  set ν : Ω := ((X.ν₂ : K) : Ω)
  set F' := F.filter fun d => β d ≠ 0 with hF'
  have hd₀' : d₀ ∈ F' := Finset.mem_filter.2 ⟨hd₀, hβ0⟩
  have hsum : ∑ d ∈ F, secondPointMapAtIdentity Y (constantsAtRatio Z j c) (β d) * ∏ l, allGaussVars Z l ^ d l =
      ∑ a : F', secondPointMapAtIdentity Y (constantsAtRatio Z j c) (β a) * ∏ l, allGaussVars Z l ^ (a : Fin (Z.m + 1) →₀ ℕ) l := by
    rw [Finset.sum_coe_sort F' (fun d => secondPointMapAtIdentity Y (constantsAtRatio Z j c) (β d) * ∏ l, allGaussVars Z l ^ d l)]
    refine (Finset.sum_filter_of_ne fun d _ h => ?_).symm
    intro h0; apply h; rw [h0, map_zero, zero_mul]
  rw [hsum]
  let cc : F' → (Fin 2 →₀ ℕ) → Ω := fun a g => γ a g * ν ^ g 0
  let ee : F' → (Fin 2 →₀ ℕ) → Fin (Z.m + 1) → ℤ := fun a g => laurentExponent Z j a (g 0) (g 1)
  have hterm : ∀ a g, cc a g * Desingularization.LogResolution.AdditiveActions.GaussSeries.laurentMonomial (allGaussVars Z) (ee a g) =
      γ a g * (secondScaleRatio Y ^ g 0 * gaussVarRatio Z j ^ g 1) * ∏ l, allGaussVars Z l ^ (a : Fin (Z.m + 1) →₀ ℕ) l := fun a g => by
    simp only [cc, ee]
    rw [mul_assoc, secondScale_pow_mul_laurentMonomial_laurentExponent]; ring
  let Sc : Subfield Ω := K.toSubfield.topologicalClosure
  have hc : ∀ a g, cc a g ∈ closure (K : Set Ω) := fun a g => by
    show γ a g * ν ^ g 0 ∈ Sc
    exact Subfield.mul_mem _ (hγcl a g) (Subfield.pow_mem _ (subset_closure (X.ν₂ : K).2) _)
  have hs : ∀ a, HasSum (fun g => cc a g * Desingularization.LogResolution.AdditiveActions.GaussSeries.laurentMonomial (allGaussVars Z) (ee a g))
      (secondPointMapAtIdentity Y (constantsAtRatio Z j c) (β a) * ∏ l, allGaussVars Z l ^ (a : Fin (Z.m + 1) →₀ ℕ) l) := fun a => by
    have e : (fun g => cc a g * Desingularization.LogResolution.AdditiveActions.GaussSeries.laurentMonomial (allGaussVars Z) (ee a g)) =
        fun g => γ a g * (secondScaleRatio Y ^ g 0 * gaussVarRatio Z j ^ g 1) * ∏ l, allGaussVars Z l ^ (a : Fin (Z.m + 1) →₀ ℕ) l := funext (hterm a)
    rw [e]; exact (hγs a).mul_right (∏ l, allGaussVars Z l ^ (a : Fin (Z.m + 1) →₀ ℕ) l)
  have ht : ∀ a, Tendsto (fun g => cc a g * Desingularization.LogResolution.AdditiveActions.GaussSeries.laurentMonomial (allGaussVars Z) (ee a g)) cofinite (𝓝 0) := fun a => by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := (tendsto_zero_iff_norm_tendsto_zero.1 (hγt a)).mul_const ‖∏ l, allGaussVars Z l ^ (a : Fin (Z.m + 1) →₀ ℕ) l‖
    rw [zero_mul] at h1
    refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) h1
    simp only [hterm, norm_mul, norm_pow, hω, one_pow, mul_one]
    have h2 : ‖secondScaleRatio Y‖ ^ g 0 ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_secondScaleRatio_le_one Y)
    have h3 := norm_nonneg (γ a g)
    have h4 := norm_nonneg (∏ l, allGaussVars Z l ^ (a : Fin (Z.m + 1) →₀ ℕ) l)
    have h5 : 0 ≤ ‖secondScaleRatio Y‖ ^ g 0 := pow_nonneg (norm_nonneg _) _
    nlinarith [mul_nonneg h3 h4, mul_le_mul_of_nonneg_left h2 (mul_nonneg h3 h4)]
  let a₀ : F' := ⟨d₀, hd₀'⟩
  have hu : ∀ a g, ee a g = ee a₀ 0 → (a, g) ≠ (a₀, 0) → cc a g = 0 := by
    intro a g he hne
    have hβa : β a ≠ 0 := (Finset.mem_filter.1 a.2).2
    have hma := hmax a (Finset.mem_filter.1 a.2).1 hβa
    have e0 := congrFun he 0
    have e1 := congrFun he j.succ
    simp only [ee, laurentExponent_zero, laurentExponent_succ] at e0 e1
    have hg0 : g 0 = 0 := by
      have : ((a : Fin (Z.m + 1) →₀ ℕ) 0 : ℤ) + (a : Fin (Z.m + 1) →₀ ℕ) j.succ ≤ (d₀ 0 : ℤ) + d₀ j.succ := by
        exact_mod_cast hma
      push_cast at e0 e1
      simp only [Pi.zero_apply, Nat.cast_zero, a₀] at e0 e1
      omega
    by_cases hg1 : g 1 = 0
    · exfalso
      apply hne
      have hg : g = 0 := finsupp_fin_two_ext (by simpa using hg0) (by simpa using hg1)
      subst hg
      have ha : (a : Fin (Z.m + 1) →₀ ℕ) = d₀ := by
        ext l
        by_cases hl0 : l = 0
        · subst hl0; simp only [Finsupp.coe_zero, Pi.zero_apply, a₀] at e0; push_cast at e0; omega
        · by_cases hlj : l = j.succ
          · subst hlj; simp only [Finsupp.coe_zero, Pi.zero_apply, a₀] at e1; push_cast at e1; omega
          · have := congrFun he l
            simp only [ee, laurentExponent_of_ne Z j _ _ _ l hl0 hlj] at this
            exact_mod_cast this
      exact Prod.ext (Subtype.ext ha) rfl
    · simp only [cc, hγz a g hg0 hg1, zero_mul]
  have key := norm_term_le_norm_sum_of_hasSum (Desingularization.LogResolution.PushedBall.ChartDynamics.isGaussTuple_variables Z) (cons_gaussRadius_gaussRadii_pos Z) cc ee hc ht _ hs a₀ 0 hu
  intro h0
  rw [h0, norm_zero] at key
  have h2 : cc a₀ 0 * Desingularization.LogResolution.AdditiveActions.GaussSeries.laurentMonomial (allGaussVars Z) (ee a₀ 0) = 0 := norm_le_zero_iff.1 key
  have hl : Desingularization.LogResolution.AdditiveActions.GaussSeries.laurentMonomial (allGaussVars Z) (ee a₀ 0) ≠ 0 := Desingularization.LogResolution.AdditiveActions.GaussSeries.laurentMonomial_ne_zero hx _
  have hc0 : cc a₀ 0 = X.Θ.act K.val 0 ((β d₀ : centerSubring X.C₁) : K) := by
    simp only [cc, a₀]; rw [hγ0]; simp
  rw [hc0] at h2
  have hne : (X.Θ.act K.val 0) ((β d₀ : centerSubring X.C₁) : K) ≠ 0 := by
    intro h
    apply hβ0
    exact Subtype.ext ((X.Θ.act K.val 0 : K →+* Ω).injective (by simp only [ZeroMemClass.coe_zero, map_zero]; exact h))
  exact mul_ne_zero hne hl h2

end Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution
