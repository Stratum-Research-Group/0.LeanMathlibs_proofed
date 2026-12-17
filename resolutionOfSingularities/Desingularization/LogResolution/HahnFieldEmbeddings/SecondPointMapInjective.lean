import Desingularization.LogResolution.HahnFieldEmbeddings.LaurentExponent
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.PushedPoint Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem secondPointMapAtIdentity_injective [CompleteSpace Ω] [IsAlgClosed Ω] (hL : HenselianFunctionValuesMemHenselization k Ω) (hk : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k) :
    Function.Injective (secondPointMapAtIdentity Y (constantsAtRatio Z j c)) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  by_contra h
  have := sum_secondPointMapAtIdentity_mul_monomial_ne_zero hL hk Z hj c {0} (fun _ => b) 0 (Finset.mem_singleton_self _) h
    (fun d hd _ => by rw [Finset.mem_singleton.1 hd])
  simp [hb] at this

theorem exists_algHom_eq_secondPointMapAtIdentity [CompleteSpace Ω] [IsAlgClosed Ω] (hL : HenselianFunctionValuesMemHenselization k Ω) (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k) :
    ∃ θ₁ : K →ₐ[k] Ω, ∀ b : centerSubring X.C₁, θ₁ (b : K) = secondPointMapAtIdentity Y (constantsAtRatio Z j c) b := by
  have := isFractionRing_centerSubring X.C₁
  have hinj := secondPointMapAtIdentity_injective hL hw Z hj c
  let f : K →+* Ω := IsFractionRing.lift hinj
  have hf : ∀ b : centerSubring X.C₁, f (b : K) = secondPointMapAtIdentity Y (constantsAtRatio Z j c) b := fun b => IsFractionRing.lift_algebraMap hinj b
  refine ⟨{ f with commutes' := fun c' => ?_ }, hf⟩
  have hm : algebraMap k K c' ∈ centerSubring X.C₁ := by
    show ((algebraMap k K c' : K) : Ω) ∈ X.C₁.R
    simpa using X.C₁.R.algebraMap_mem c'
  have hσ : ∀ i, ‖((X.ν₂ : K) : Ω) * (constantsAtRatio Z j c i / Y.u)‖ ≤ 1 := fun i => by
    have e : ((X.ν₂ : K) : Ω) * (constantsAtRatio Z j c i / Y.u) = constantsAtRatio Z j c i * secondScaleRatio Y := by simp only [secondScaleRatio]; ring
    rw [e, norm_mul]
    exact mul_le_one₀ (norm_constantsAtRatio_le_one hw Z hj c i) (norm_nonneg _) (norm_secondScaleRatio_le_one Y)
  have h1 := hf ⟨_, hm⟩
  have h2 := (X.h₂ true).const _ (isAdmissible_evalPoint X.C₂ hσ) c' ⟨_, hm⟩ (firstToSecondCenterSubring X ⟨_, hm⟩) rfl rfl
  change f (algebraMap k K c') = algebraMap k Ω c'
  rw [h1]
  simp only [secondPointMapAtIdentity]
  rw [h2]
  simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint_apply, firstToSecondCenterSubring]

theorem eval₂Hom_variables_injective [CompleteSpace Ω] [IsAlgClosed Ω] (hL : HenselianFunctionValuesMemHenselization k Ω) (hk : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k) (θ₁ : K →ₐ[k] Ω)
    (hθ : ∀ b : centerSubring X.C₁, θ₁ (b : K) = secondPointMapAtIdentity Y (constantsAtRatio Z j c) b) :
    Function.Injective (eval₂Hom (θ₁ : K →+* Ω) (allGaussVars Z)) := by
  classical
  have := isFractionRing_centerSubring X.C₁
  rw [injective_iff_map_eq_zero]
  intro q hq
  by_contra hq0
  obtain ⟨⟨bb, hbb⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (centerSubring X.C₁))
    (q.support.image q.coeff)
  have hI : ∀ d, IsLocalization.IsInteger (centerSubring X.C₁) (bb • q.coeff d) := fun d => by
    by_cases hd : d ∈ q.support
    · exact hint _ (Finset.mem_image_of_mem _ hd)
    · rw [notMem_support_iff.1 hd, smul_zero]; exact IsLocalization.isInteger_zero
  choose β hβ using hI
  have hne : q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h; exact hq0 (MvPolynomial.support_eq_empty.1 h)
  obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image q.support (fun d => d 0 + d j.succ) hne
  have hbb0 : (bb : K) ≠ 0 := by
    intro h0; exact nonZeroDivisors.ne_zero hbb (Subtype.ext h0)
  have hβv : ∀ d, ((β d : centerSubring X.C₁) : K) = (bb : K) * q.coeff d := fun d => by
    have := hβ d
    rw [Algebra.smul_def] at this
    exact this
  have hβ0 : β d₀ ≠ 0 := by
    intro h0
    have h1 := hβv d₀
    rw [h0] at h1
    exact mul_ne_zero hbb0 (mem_support_iff.1 hd₀) (by simpa using h1.symm)
  have hsum : ∑ d ∈ q.support, secondPointMapAtIdentity Y (constantsAtRatio Z j c) (β d) * ∏ l, allGaussVars Z l ^ d l =
      θ₁ (bb : K) * eval₂ (θ₁ : K →+* Ω) (allGaussVars Z) q := by
    rw [MvPolynomial.eval₂_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← hθ, hβv, map_mul, mul_assoc]
    rfl
  have h0 : eval₂ (θ₁ : K →+* Ω) (allGaussVars Z) q = 0 := hq
  exact sum_secondPointMapAtIdentity_mul_monomial_ne_zero hL hk Z hj c q.support β d₀ hd₀ hβ0 (fun d hd _ => hmax d hd) (by rw [hsum, h0, mul_zero])

end Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution
