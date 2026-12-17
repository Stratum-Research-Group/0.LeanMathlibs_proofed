import Desingularization.LogResolution.StableChartRefinement.DerivationOfThetaAtZero
open IntermediateField Matrix Filter Topology Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω]
variable {κg : Subfield Ω} [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem infLogJacobianNorm_le_nnnorm_det_embedding (hD : DualDerivationsExistUnique k Ω (normValuation Ω)) (hT : PresentedFunctionTateExpansion.{u}) (hG : RestrictedPowerSeriesGaussNorm.{u}) (Y : PushedValuation X)
    (C'' : ValuationChart (normValuation Ω) K) (hLE : X.C₁.IsDominatedBy C'') {d : C''.CoordinateIndex → Derivation k K Ω} (hd : C''.IsDualDerivations d)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθε : θ < C''.infLogJacobianNorm) (hε1 : C''.infLogJacobianNorm ≤ 1)
    (hP : ∀ f : K, ‖thetaAtZero X f - f‖ ≤ θ * ‖(f : Ω)‖)
    (Dr : X.C₁.CoordinateIndex → Derivation k (closureAdjoinParameters Y) Ω)
    (hDr : ∀ i (f : K), Dr i ⟨f, le_closureAdjoinParameters Y f.2⟩ = d (chartIdxEquiv X.C₁ C'' i) f)
    (hb : ∀ i (g : closureAdjoinParameters Y), ‖Dr i g‖₊ * C''.infLogJacobianNorm ≤ ‖(g : Ω)‖₊)
    (hu : ∀ i (g : closureAdjoinParameters Y), (g : Ω) = Y.u → Dr i g = 0) (hs : ∀ i l (g : closureAdjoinParameters Y), (g : Ω) = Y.s' l → Dr i g = 0)
    (qt qn : X.C₁.CoordinateIndex → adjoinTuple K ![Y.u]) (hqt : ∀ j, (qt j : Ω) = X.C₁.coords j) (hqn : ∀ j, (qn j : Ω) = X.C₁.logNormalizer j) :
    X.C₁.infLogJacobianNorm ≤
      ‖det (of fun i j => Dr i ⟨Y.Q (qt j), fieldRange_embedding_le_closureAdjoinParameters hT Y ⟨qt j, rfl⟩⟩ / Y.Q (qn j))‖₊ := by
  set ε : ℝ≥0 := C''.infLogJacobianNorm
  have hεpos : (0 : ℝ) < ε := hθ0.trans_lt hθε
  have hθ1 : θ < 1 := hθε.trans_le (by exact_mod_cast hε1)
  have hPE : ∀ f : K, thetaAtZero X f ∈ closureAdjoinParameters Y := fun f => mem_closureAdjoinParameters_of_mem_closure Y (thetaAtZero_mem_closure hT X f)
  have hbM : ∀ i (g : closureAdjoinParameters Y), ‖Dr i g‖₊ ≤ ε⁻¹ * ‖(g : Ω)‖₊ := by
    intro i g
    have hε0 : (0 : ℝ≥0) < ε := by exact_mod_cast hεpos
    rw [← div_eq_inv_mul, le_div_iff₀ hε0]; exact hb i g
  have hK : ∀ i (f : K), Dr i ⟨f, le_closureAdjoinParameters Y f.2⟩ ∈ K := fun i f => by
    rw [hDr]; exact ((hD K C'').2 d hd).2.2.1 _ f
  let bt : X.C₁.CoordinateIndex → centerSubring X.C₃ := fun j => ⟨coordInField X.C₁ j, LogNormalizer.firstChart_centerRing_le_thirdChart X (X.C₁.coords_mem j)⟩
  have hser : ∀ i j, IsNullSeriesValue (closureSubring K) (scaledParameter Y) (Dr i ⟨Y.Q (qt j), fieldRange_embedding_le_closureAdjoinParameters hT Y ⟨qt j, rfl⟩⟩)
      (Dr i ⟨thetaAtZero X (coordInField X.C₁ j), hPE _⟩) := fun i j =>
    isNullSeriesValue_derivation_embedding_thetaAtZero hT Y (Dr i) ε⁻¹ (hbM i) (hK i) (hu i) (hs i) (bt j) (qt j) (hqt j) _ (hPE _)
  have hdet := isNullSeriesValue_det _ _ hser
  have hge := norm_le_norm_of_isNullSeriesValue hG K.toSubfield (radius Y) (by exact_mod_cast radius_pos Y) (by exact_mod_cast radius_le_one Y)
    (PushedPoint.isGaussTupleOver_of_isGaussTuple (isGaussTuple_scaledParameter Y)) (fun i => (norm_scaledParameter Y i).le) hdet
  have hA : (of fun i j => Dr i ⟨Y.Q (qt j), fieldRange_embedding_le_closureAdjoinParameters hT Y ⟨qt j, rfl⟩⟩ / Y.Q (qn j)) =
      of fun i j => (Y.Q (qn j))⁻¹ * (of fun i j => Dr i ⟨Y.Q (qt j), fieldRange_embedding_le_closureAdjoinParameters hT Y ⟨qt j, rfl⟩⟩) i j := by
    ext i j; simp [div_eq_inv_mul]
  have hA0 : (of fun i j => Dr i ⟨thetaAtZero X (coordInField X.C₁ j), hPE _⟩ / thetaAtZero X (nuInField X.C₁ j)) =
      of fun i j => (thetaAtZero X (nuInField X.C₁ j))⁻¹ * (of fun i j => Dr i ⟨thetaAtZero X (coordInField X.C₁ j), hPE _⟩) i j := by
    ext i j; simp [div_eq_inv_mul]
  have h0 := infLogJacobianNorm_le_nnnorm_det hD (le_closureAdjoinParameters Y) X.C₁ C'' hLE hd (thetaAtZero X) hPE θ hθ0 hθε hε1 hP Dr hDr hb
  rw [hA0, det_mul_row] at h0
  rw [hA, det_mul_row]
  have hnorm : ∀ j, ‖Y.Q (qn j)‖₊ = ‖thetaAtZero X (nuInField X.C₁ j)‖₊ := by
    intro j
    have h1 : ‖Y.Q (qn j)‖ = ‖X.C₁.logNormalizer j‖ :=
      norm_embedding_eq_of_isMonomial Y ⟨nuInField X.C₁ j, LogNormalizer.firstChart_centerRing_le_thirdChart X (LogNormalizer.logNormalizer_mem_centerRing X.C₁ j)⟩ (LogNormalizer.isMonomial_thirdChart_of_firstChart X (LogNormalizer.isMonomial_logNormalizer X.C₁ j)) (qn j) (hqn j)
    have h2 : ‖thetaAtZero X (nuInField X.C₁ j)‖ = ‖X.C₁.logNormalizer j‖ := Desingularization.HenselianFunctions.DualNumberJacobian.norm_eq_of_norm_sub_le_mul hθ1 (hP _)
    exact NNReal.eq (by simp [h1, h2])
  have hprod : ‖∏ j, (Y.Q (qn j))⁻¹‖₊ = ‖∏ j, (thetaAtZero X (nuInField X.C₁ j))⁻¹‖₊ := by
    simp only [nnnorm_prod, nnnorm_inv, hnorm]
  rw [nnnorm_mul, hprod]
  rw [nnnorm_mul] at h0
  refine h0.trans (mul_le_mul_of_nonneg_left ?_ bot_le)
  have : ‖det (of fun i j => Dr i ⟨thetaAtZero X (coordInField X.C₁ j), hPE _⟩)‖ ≤
      ‖det (of fun i j => Dr i ⟨Y.Q (qt j), fieldRange_embedding_le_closureAdjoinParameters hT Y ⟨qt j, rfl⟩⟩)‖ := hge
  exact_mod_cast this

end Desingularization.LogResolution.PushedBall.DerivationExtension
