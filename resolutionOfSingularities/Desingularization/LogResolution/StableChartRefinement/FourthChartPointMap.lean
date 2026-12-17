import Desingularization.LogResolution.StableChartRefinement.GaussTupleScaling
open IntermediateField MvPolynomial Filter Topology Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

theorem prod_pow_eq_pow_degree {e : ℕ} (r : ℝ) (d : Fin e →₀ ℕ) : ∏ i, r ^ d i = r ^ d.degree := by
  rw [Finsupp.degree_eq_sum, Finset.prod_pow_eq_pow_sum]

theorem exists_map_eq_of_coeff_mem {e : ℕ} (q : MvPolynomial (Fin e) Ω) (hq : ∀ d, q.coeff d ∈ K) :
    ∃ q' : MvPolynomial (Fin e) K, map (K.val : K →+* Ω) q' = q := by
  classical
  refine ⟨∑ d ∈ q.support, monomial d ⟨q.coeff d, hq d⟩, ?_⟩
  ext d
  rw [coeff_map, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' q.support d]
  split_ifs with hd
  · rfl
  · simp [notMem_support_iff.1 hd]

theorem isGaussTupleOver_of_isGaussTuple {e : ℕ} {σ : Fin e → Ω} {r : ℝ≥0} (h : IsGaussTuple (normValuation Ω) K.val σ (fun _ => r)) :
    IsGaussTupleOver (K.toSubfield : Set Ω) σ r := by
  intro q hq d
  obtain ⟨q', rfl⟩ := exists_map_eq_of_coeff_mem q hq
  have key := (norm_eq_and_le_of_isGaussTuple h).2 q' d
  rw [coeff_map, eval_map]
  simpa [norm_prod, norm_pow, (norm_eq_and_le_of_isGaussTuple h).1, prod_pow_eq_pow_degree] using key

theorem fourthPointMap_evalPoint_zero (X : ChartTower p K a FF ℓA) :
    X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) 0) = restrictPoint (X.Θ.act K.val 0) (centerSubring X.C₃) := by
  have hact := X.h₄.act K.val 0 (fun f => rfl) (fun l => by simp)
  have e0 : (fun l => K.val (X.ν₄ : K) * (0 : Fin X.e → Ω) l) = (0 : Fin X.e → Ω) := by
    funext; simp
  rw [e0] at hact
  exact hact

theorem fourthPointMap_evalPoint_injective_of_isGaussTuple [CompleteSpace Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hT : PresentedFunctionTateExpansion.{u}) (hG : RestrictedPowerSeriesGaussNorm.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (X : ChartTower p K a FF ℓA)
    {σ : Fin X.e → Ω} {r : ℝ≥0} (hr0 : 0 < r) (hr1 : r ≤ 1) (hσ : IsGaussTuple (normValuation Ω) K.val σ (fun _ => r)) :
    Function.Injective (X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) σ)) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨c, hc1, hc2, hc3, hc4⟩ := exists_hasSum_fourthPointMap_expansion hT hL X b
  have hσn : ∀ i, ‖σ i‖ = r := (norm_eq_and_le_of_isGaussTuple hσ).1
  have hs := hc4 σ (fun i => (hσn i).le.trans (by exact_mod_cast hr1))
  obtain ⟨d₀, h1, h2⟩ := hG Ω K.toSubfield X.e σ r (by exact_mod_cast hr0) (by exact_mod_cast hr1)
    (isGaussTupleOver_of_isGaussTuple hσ) (fun i => (hσn i).le) c hc2 hc3
  rw [hs.tsum_eq, hb, norm_zero] at h1
  have hc0 : ∀ d, c d = 0 := fun d => by
    have h3 := (h2 d).trans h1.symm.le
    have hpos : 0 < (r : ℝ) ^ d.degree := pow_pos (by exact_mod_cast hr0) _
    by_contra hne
    have hm := mul_pos (norm_pos_iff.2 hne) hpos
    linarith
  have h0 := hc4 0 (by simp)
  have h00 : HasSum (fun d => c d * ∏ i, (0 : Fin X.e → Ω) i ^ d i) 0 := by
    simp only [hc0, zero_mul]; exact hasSum_zero
  have hval := h0.unique h00
  rw [fourthPointMap_evalPoint_zero] at hval
  have hb0 : (b : K) = 0 :=
    (X.Θ.act K.val 0 : K →+* Ω).injective (by rw [map_zero]; exact hval)
  exact Subtype.ext hb0

theorem isFractionRing_centerSubring (C : ValuationChart (normValuation Ω) K) : IsFractionRing (centerSubring C) K := by
  have : FaithfulSMul (centerSubring C) K := ⟨fun h => by
    have h1 := h 1
    rw [Subring.smul_def, Subring.smul_def, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
    exact Subtype.ext h1⟩
  refine IsFractionRing.of_field (centerSubring C) K (fun z => ?_)
  obtain ⟨κ0, B, hB, hR⟩ := C.aff
  obtain ⟨g, hg, h, hh, hz⟩ := (hB.2.2 z).1 z.2
  have mK : ∀ x ∈ B, x ∈ K := fun x hx => (hB.2.2 x).2 ⟨x, hx, 1, one_mem _, by simp⟩
  have mR : ∀ x ∈ B, x ∈ C.R := fun x hx => by
    show x ∈ (C.R : Set Ω); rw [hR]; exact ⟨x, hx, 1, one_mem _, by simp, by simp⟩
  refine ⟨⟨⟨g, mK g hg⟩, mR g hg⟩, ⟨⟨h, mK h hh⟩, mR h hh⟩, ?_⟩
  apply Subtype.ext
  rw [hz]; rfl

theorem exists_algHom_eq_fourthPointMap_of_injective (X : ChartTower p K a FF ℓA) {σ : Fin X.e → Ω} (hσ1 : ∀ i, ‖σ i‖ ≤ 1)
    (hinj : Function.Injective (X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) σ))) :
    ∃ Q₀ : K →ₐ[k] Ω, ∀ b : centerSubring X.C₃, Q₀ (b : K) = X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) σ) b := by
  have := isFractionRing_centerSubring X.C₃
  let f : K →+* Ω := IsFractionRing.lift hinj
  have hf : ∀ b : centerSubring X.C₃, f (b : K) = X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) σ) b := fun b =>
    IsFractionRing.lift_algebraMap hinj b
  refine ⟨{ f with commutes' := fun c => ?_ }, hf⟩
  have hm : algebraMap k K c ∈ centerSubring X.C₃ := by
    show ((algebraMap k K c : K) : Ω) ∈ X.C₃.R
    simpa using X.C₃.R.algebraMap_mem c
  have h1 := hf ⟨_, hm⟩
  have h2 := X.h₄.const _ (isAdmissible_evalPoint X.C₄ hσ1) c ⟨_, hm⟩ (liftToFinerChart X ⟨_, hm⟩) rfl rfl
  change f (algebraMap k K c) = algebraMap k Ω c
  rw [h1, h2]
  simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint_apply, liftToFinerChart]

end PushedPoint
end Desingularization.LogResolution.PushedBall
