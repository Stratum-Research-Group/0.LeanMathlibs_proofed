import Desingularization.LogResolution.StableChartRefinement.GaussRadiusBounds
open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

theorem exists_mem_norm_eq_of_mem_closure {c : Ω} (hc : c ∈ closure (K : Set Ω)) (h0 : c ≠ 0) : ∃ h ∈ K, ‖h‖ = ‖c‖ := by
  obtain ⟨h, hK, hd⟩ := Metric.mem_closure_iff.1 hc ‖c‖ (norm_pos_iff.2 h0)
  refine ⟨h, hK, norm_eq_of_norm_sub_lt ?_⟩
  rw [dist_eq_norm] at hd
  rwa [← norm_neg, neg_sub]

noncomputable def radius (D : PushedPointData X L) : ℝ≥0 := D.Y.ru⁻¹ * ‖((X.ν₄ : K) : Ω)‖₊

theorem le_of_pushedPointData (D : PushedPointData X L) : K ≤ L := le_sup_left.trans D.hLa

theorem isGaussTuple_fourthScale_mul_tau (D : PushedPointData X L) :
    IsGaussTuple (normValuation Ω) K.val (fun i => ((X.ν₄ : K) : Ω) * D.τ i) (fun _ => radius D) := by
  have h1 := isGaussTuple_comp_of_injective D.hτc (Fin.castAdd_injective X.e X.e)
  have e1 : (Fin.append D.τ D.Y.c ∘ Fin.castAdd X.e) = D.τ := by funext i; simp
  have e2 : (Fin.append (fun _ : Fin X.e => D.Y.ru⁻¹) (1 : Fin X.e → ℝ≥0) ∘ Fin.castAdd X.e) =
      fun _ : Fin X.e => D.Y.ru⁻¹ := by funext i; simp
  rw [e1, e2] at h1
  have := isGaussTuple_mul (isGaussTuple_mono (le_of_pushedPointData D) h1) (fun _ => (X.ν₄ : K))
  simpa [mul_comm, radius] using this

theorem radius_pos (D : PushedPointData X L) : 0 < radius D := mul_pos (inv_pos.2 D.Y.ru_pos) (nnnorm_pos.2 (fourthScale_ne_zero X))

theorem radius_le_one (D : PushedPointData X L) : radius D ≤ 1 := by
  have h2 := nnnorm_fourthScale_lt_gaussRadius D
  calc radius D ≤ D.Y.ru⁻¹ * D.Y.ru := by unfold radius; gcongr
    _ = 1 := inv_mul_cancel₀ D.Y.ru_pos.ne'

theorem exists_hasSum_baseEmbedding_dominant_term [CompleteSpace Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hT : PresentedFunctionTateExpansion.{u}) (hG : RestrictedPowerSeriesGaussNorm.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedPointData X L)
    (b : centerSubring X.C₃) :
    ∃ c : (Fin X.e →₀ ℕ) → Ω, (∀ d, ‖c d‖ ≤ 1) ∧ Tendsto c cofinite (𝓝 0) ∧
      (∀ d, c d ∈ closure (K : Set Ω)) ∧
      (∀ s : Fin X.e → Ω, (∀ i, ‖s i‖ ≤ 1) →
        HasSum (fun d => c d * ∏ i, s i ^ d i) (X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) s) b)) ∧
      HasSum (fun d => c d * ∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i) (D.Q₀ (b : K)) ∧
      ∃ d₀, ‖D.Q₀ (b : K)‖ = ‖c d₀‖ * (radius D : ℝ) ^ d₀.degree ∧
        ∀ d, ‖c d‖ * (radius D : ℝ) ^ d.degree ≤ ‖c d₀‖ * (radius D : ℝ) ^ d₀.degree := by
  obtain ⟨c, hc1, hc2, hc3, hc4⟩ := exists_hasSum_fourthPointMap_expansion hT hL X b
  have hs := hc4 _ (norm_fourthScale_mul_tau_le_one D)
  rw [← D.hQ₀] at hs
  have hσn : ∀ i, ‖((X.ν₄ : K) : Ω) * D.τ i‖ = radius D := (norm_eq_and_le_of_isGaussTuple (isGaussTuple_fourthScale_mul_tau D)).1
  obtain ⟨d₀, h1, h2⟩ := hG Ω K.toSubfield X.e _ (radius D) (by exact_mod_cast radius_pos D)
    (by exact_mod_cast radius_le_one D) (isGaussTupleOver_of_isGaussTuple (isGaussTuple_fourthScale_mul_tau D)) (fun i => (hσn i).le) c hc2 hc3
  rw [hs.tsum_eq] at h1
  exact ⟨c, hc1, hc2, hc3, hc4, hs, d₀, h1, h2⟩

end PushedPoint
end Desingularization.LogResolution.PushedBall
