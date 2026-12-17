import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LaurentExponent
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SurfaceSubstitution
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem secondExtensionAtScaledPoint_injective [CompleteSpace Ω] (hL : HenselianFunctionValuesMemHenselization k Ω)
    (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (hc : ∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) : Function.Injective (secondExtensionAtScaledPoint Y (evalConstantsAtRatio Z j c)) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  by_contra h
  have := sum_mul_prod_variables_ne_zero hL Z hj c hc {0} (fun _ => b) 0 (Finset.mem_singleton_self _) h
    (fun d hd _ => by rw [Finset.mem_singleton.1 hd])
  simp [hb] at this

theorem exists_algHom_eq_secondExtensionAtScaledPoint [CompleteSpace Ω] (hL : HenselianFunctionValuesMemHenselization k Ω)
    (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (hc : ∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) :
    ∃ θ₁ : K →ₐ[k] Ω, ∀ b : chartSubring X.C₁, θ₁ (b : K) = secondExtensionAtScaledPoint Y (evalConstantsAtRatio Z j c) b := by
  have := isFractionRing_chartSubring X.C₁
  have hinj := secondExtensionAtScaledPoint_injective hL Z hj c hc
  let f : K →+* Ω := IsFractionRing.lift hinj
  have hf : ∀ b : chartSubring X.C₁, f (b : K) = secondExtensionAtScaledPoint Y (evalConstantsAtRatio Z j c) b :=
    fun b => IsFractionRing.lift_algebraMap hinj b
  have hO : ∀ c' : k, normValuation Ω (algebraMap k Ω c') ≤ 1 → f (algebraMap k K c') = algebraMap k Ω c' := ?_
  · refine ⟨{ f with commutes' := fun c' => ?_ }, hf⟩
    change f (algebraMap k K c') = algebraMap k Ω c'
    by_cases h : normValuation Ω (algebraMap k Ω c') ≤ 1
    · exact hO c' h
    · have hi : normValuation Ω (algebraMap k Ω c'⁻¹) ≤ 1 := by
        rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 h).le
      have h2 := hO c'⁻¹ hi
      rw [map_inv₀, map_inv₀, map_inv₀] at h2
      exact inv_injective h2
  intro c' hc'
  have hm : algebraMap k K c' ∈ chartSubring X.C₁ := by
    show ((algebraMap k K c' : K) : Ω) ∈ X.C₁.R
    exact Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one X.C₁.R hc'
  have hσ : ∀ i, ‖((X.ν₂ : K) : Ω) * (evalConstantsAtRatio Z j c i / Y.u)‖ ≤ 1 := fun i => by
    have e : ((X.ν₂ : K) : Ω) * (evalConstantsAtRatio Z j c i / Y.u) = evalConstantsAtRatio Z j c i * secondScaleRatio Y := by
      simp only [secondScaleRatio]; ring
    rw [e, norm_mul]
    exact mul_le_one₀ (norm_evalConstantsAtRatio_le_one Z hj c hc i) (norm_nonneg _) (norm_secondScaleRatio_le_one Y)
  have h1 := hf ⟨_, hm⟩
  have h2 := (X.h₂ true).const _ (isAdmissiblePoint_evalPoint_of_norm_le_one X.C₂ hσ) c' ⟨_, hm⟩ (liftToSecondChart X ⟨_, hm⟩) rfl rfl
  rw [h1]
  simp only [secondExtensionAtScaledPoint]
  rw [h2]
  simp [evalPoint, restrictPoint_apply, liftToSecondChart]

theorem eval₂Hom_variables_injective [CompleteSpace Ω] (hL : HenselianFunctionValuesMemHenselization k Ω)
    (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (hc : ∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) (θ₁ : K →ₐ[k] Ω)
    (hθ : ∀ b : chartSubring X.C₁, θ₁ (b : K) = secondExtensionAtScaledPoint Y (evalConstantsAtRatio Z j c) b) :
    Function.Injective (eval₂Hom (θ₁ : K →+* Ω) (allVars Z)) := by
  classical
  have := isFractionRing_chartSubring X.C₁
  rw [injective_iff_map_eq_zero]
  intro q hq
  by_contra hq0
  obtain ⟨⟨bb, hbb⟩, hint⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (chartSubring X.C₁))
      (q.support.image q.coeff)
  have hI : ∀ d, IsLocalization.IsInteger (chartSubring X.C₁) (bb • q.coeff d) := fun d => by
    by_cases hd : d ∈ q.support
    · exact hint _ (Finset.mem_image_of_mem _ hd)
    · rw [notMem_support_iff.1 hd, smul_zero]; exact IsLocalization.isInteger_zero
  choose β hβ using hI
  have hne : q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h; exact hq0 (MvPolynomial.support_eq_empty.1 h)
  obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image q.support (fun d => d 0 + d j.succ) hne
  have hbb0 : (bb : K) ≠ 0 := by
    intro h0; exact nonZeroDivisors.ne_zero hbb (Subtype.ext h0)
  have hβv : ∀ d, ((β d : chartSubring X.C₁) : K) = (bb : K) * q.coeff d := fun d => by
    have := hβ d
    rw [Algebra.smul_def] at this
    exact this
  have hβ0 : β d₀ ≠ 0 := by
    intro h0
    have h1 := hβv d₀
    rw [h0] at h1
    exact mul_ne_zero hbb0 (mem_support_iff.1 hd₀) (by simpa using h1.symm)
  have hsum : ∑ d ∈ q.support, secondExtensionAtScaledPoint Y (evalConstantsAtRatio Z j c) (β d) * ∏ l, allVars Z l ^ d l =
      θ₁ (bb : K) * eval₂ (θ₁ : K →+* Ω) (allVars Z) q := by
    rw [MvPolynomial.eval₂_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← hθ, hβv, map_mul, mul_assoc]
    rfl
  have h0 : eval₂ (θ₁ : K →+* Ω) (allVars Z) q = 0 := hq
  exact sum_mul_prod_variables_ne_zero hL Z hj c hc q.support β d₀ hd₀ hβ0 (fun d hd _ => hmax d hd)
    (by rw [hsum, h0, mul_zero])

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SurfaceSubstitution
