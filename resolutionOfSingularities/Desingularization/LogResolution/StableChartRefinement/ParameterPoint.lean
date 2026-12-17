import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.ConstantParameterPoint
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
namespace PushedChartHenselizationContains
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem firstChart_centerRing_le_thirdChart : X.C₁.R ≤ X.C₃.R := fun _ h => (X.h₃ true).le.1.1 ((X.h₂ true).le.1.1 h)

theorem ofBaseField_ne_zero (Z : GaussExtension Y) {z : K} (hz : z ≠ 0) : ofBaseField Z z ≠ 0 := by
  intro h; apply hz
  have : ((ofBaseField Z z : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : Ω) = 0 := by rw [h]; rfl
  exact Subtype.ext this

noncomputable def parameterDivUnit (Y : PushedValuationWithFamilies X) (w : Fin X.e → Ω) : Fin X.e → Ω := fun i => w i / Y.u

noncomputable def pointAtParameter (Y : PushedValuationWithFamilies X) (w : Fin X.e → Ω) : MvPolynomial (Fin X.e) (centerSubring X.C₄) →+* Ω :=
  Desingularization.HenselianFunctions.evalPoint (identityPoint X) fun i => identityPoint X X.ν₄ * parameterDivUnit Y w i

theorem norm_parameterDivUnit_le_inv_gaussRadius {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1) (i : Fin X.e) : ‖parameterDivUnit Y w i‖ ≤ (Y.ru : ℝ)⁻¹ := by
  simp only [parameterDivUnit, norm_div, norm_gaussVariable]
  exact div_le_of_le_mul₀ (NNReal.coe_nonneg _) (by positivity)
    (by rw [inv_mul_cancel₀ (by exact_mod_cast (ne_of_gt Y.ru_pos))]; exact hw i)

theorem norm_mul_parameterDivUnit_le_one {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1) (i : Fin X.e) {ν : Ω} (hν : X.ρ * ‖ν‖₊ ≤ 1) :
    ‖ν * parameterDivUnit Y w i‖ ≤ 1 := by
  rw [norm_mul]
  have h1 : ‖parameterDivUnit Y w i‖ ≤ X.ρ := (norm_parameterDivUnit_le_inv_gaussRadius hw i).trans (inv_gaussRadius_le_radius Y)
  have h2 : (X.ρ : ℝ) * ‖ν‖ ≤ 1 := by exact_mod_cast hν
  calc ‖ν‖ * ‖parameterDivUnit Y w i‖ ≤ ‖ν‖ * X.ρ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = X.ρ * ‖ν‖ := mul_comm _ _
    _ ≤ 1 := h2

theorem isAdmissible_pointAtParameter {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₄) X.e) (pointAtParameter Y w) := by
  refine PointExtension.isAdmissible_evalPoint_of_norm_le_one (centerSubring X.C₄) (identityPoint X) (fun r => ⟨norm_identityPoint_le_one r, fun h => ?_⟩) _ (fun i => ?_)
  · have : normValuation Ω (((r : K) : Ω)) < 1 := h
    rw [normValuation_eq_nnnorm] at this
    exact_mod_cast this
  · exact norm_mul_parameterDivUnit_le_one hw i X.ν_le.2.2

theorem pointAtConstantParameter_eq_pointAtParameter (c : Fin X.e → k) : pointAtConstantParameter Y c = pointAtParameter Y (fun i => algebraMap k Ω (c i)) := rfl

theorem norm_aeval_le_one (hB : IsLargeHahnField k Ω) {ω : Ω} (hω : ‖ω‖ ≤ 1) (g : Polynomial k) :
    ‖Polynomial.aeval ω g‖ ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [Algebra.smul_def, norm_mul, norm_pow]
  exact mul_le_one₀ (norm_algebraMap_le_one hB _) (by positivity) (pow_le_one₀ (norm_nonneg _) hω)

theorem norm_constantsAtRatio_le_one (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (i : Fin X.e) : ‖constantsAtRatio Z j c i‖ ≤ 1 := by
  refine norm_aeval_le_one hB ?_ (c i)
  have hb : ‖Z.b j‖₊ = Z.r j := Z.gauss.1 j
  have hu : ‖Y.u‖ = Y.ru := norm_gaussVariable Y
  have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
  rw [norm_div, hu, ← coe_nnnorm, hb, hj, div_self hr.ne']

theorem apply_ofBaseField_eq_fourthPointMap (hB : IsLargeHahnField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.LogResolution.IsPerfectPrimeField k)
    {Z : GaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
    {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} (hϑ : IsSpecialisationAt Z j c ϑ)
    (b : centerSubring X.C₁) (b₃ : centerSubring X.C₃) (hbb : (b : K) = b₃) : ϑ (ofBaseField Z (b : K)) = X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) b₃ := by
  let π₂ : centerSubring X.C₂ →+* Ω := K.val.toRingHom.comp (centerSubring X.C₂).subtype
  have hw := norm_constantsAtRatio_le_one hB Z hj c
  have h1 := hϑ.1 π₂ (fun _ => rfl) b (ofBaseField Z (b : K)) rfl
  have := hc; have := hΩ
  have h2 := AdditiveWords.ScaledPointMaps.secondPointMapAtScaled_eq_fourthPointMapAtScaled Z b b₃ hbb _ hw
  rw [AdditiveWords.ScaledPointMaps.secondPointMapAtScaled, AdditiveWords.ScaledPointMaps.fourthPointMapAtScaled, AdditiveWords.ScaledPointMaps.evalPoint_comp_scaleVarsHom, AdditiveWords.ScaledPointMaps.evalPoint_comp_scaleVarsHom, AdditiveWords.ScaledPointMaps.integerInclusion_comp_centerSubringToInteger,
    AdditiveWords.ScaledPointMaps.integerInclusion_comp_centerSubringToInteger] at h2
  have e2 : (fun i => AdditiveWords.ScaledPointMaps.integerInclusion Z (AdditiveWords.ScaledPointMaps.secondScaleDivGaussVariable Z) * constantsAtRatio Z j c i) = fun i => π₂ X.ν₂ * (constantsAtRatio Z j c i / Y.u) :=
    funext fun i => by
      show ((X.ν₂ : K) : Ω) / Y.u * constantsAtRatio Z j c i = ((X.ν₂ : K) : Ω) * (constantsAtRatio Z j c i / Y.u); ring
  have e4 : (fun i => AdditiveWords.ScaledPointMaps.integerInclusion Z (AdditiveWords.ScaledPointMaps.fourthScaleDivGaussVariable Z) * constantsAtRatio Z j c i) = fun i => identityPoint X X.ν₄ * parameterDivUnit Y (constantsAtRatio Z j c) i :=
    funext fun i => by
      show ((X.ν₄ : K) : Ω) / Y.u * constantsAtRatio Z j c i = ((X.ν₄ : K) : Ω) * (constantsAtRatio Z j c i / Y.u); ring
  rw [e2, e4] at h2
  rw [h1]; exact h2

theorem apply_eq_fourthPointMap_of_isSpecialisationAt (hB : IsLargeHahnField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.LogResolution.IsPerfectPrimeField k)
    {Z : GaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
    {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} (hϑ : IsSpecialisationAt Z j c ϑ)
    (b : centerSubring X.C₃) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) = ((b : K) : Ω)) :
    ϑ f = X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) b := by
  obtain ⟨κ, B, hB1, hRB⟩ := X.C₁.aff
  have hBR : ∀ g ∈ B, g ∈ X.C₁.R := fun g hg => by
    rw [← SetLike.mem_coe, hRB]; exact ⟨g, hg, 1, one_mem _, map_one _, (div_one g).symm⟩
  have hBK : ∀ g ∈ B, g ∈ K := fun g hg => (hB1.2.2 g).2 ⟨g, hg, 1, one_mem _, (div_one g).symm⟩
  obtain ⟨g, hg, h, hh, hgh⟩ := (hB1.2.2 ((b : K) : Ω)).1 (b : K).2
  have hfb : f = ofBaseField Z (b : K) := Subtype.ext hf
  subst hfb
  by_cases h0 : h = 0
  · have hb0 : (b : K) = 0 := by
      apply Subtype.ext; show ((b : K) : Ω) = 0; rw [hgh, h0, div_zero]
    have hb0' : b = 0 := Subtype.ext hb0
    subst hb0'
    have : ofBaseField Z ((0 : centerSubring X.C₃) : K) = 0 := Subtype.ext (by rfl)
    rw [this, map_zero, map_zero]
  let gK : K := ⟨g, hBK g hg⟩
  let hK : K := ⟨h, hBK h hh⟩
  let g₁ : centerSubring X.C₁ := ⟨gK, hBR g hg⟩
  let h₁ : centerSubring X.C₁ := ⟨hK, hBR h hh⟩
  let g₃ : centerSubring X.C₃ := ⟨gK, firstChart_centerRing_le_thirdChart (hBR g hg)⟩
  let h₃ : centerSubring X.C₃ := ⟨hK, firstChart_centerRing_le_thirdChart (hBR h hh)⟩
  have eg := apply_ofBaseField_eq_fourthPointMap hB hc hΩ hk hj hϑ g₁ g₃ rfl
  have eh := apply_ofBaseField_eq_fourthPointMap hB hc hΩ hk hj hϑ h₁ h₃ rfl
  have hK0 : hK ≠ 0 := fun e => h0 (congrArg Subtype.val e)
  have ehne : ϑ (ofBaseField Z hK) ≠ 0 := by
    intro e; exact ofBaseField_ne_zero Z hK0 ((map_eq_zero_iff ϑ ϑ.toRingHom.injective).1 e)
  have hmul3 : b * h₃ = g₃ := by
    apply Subtype.ext; apply Subtype.ext
    show ((b : K) : Ω) * h = g
    rw [hgh]; field_simp
  have hmulL : ofBaseField Z (b : K) * ofBaseField Z hK = ofBaseField Z gK := by
    apply Subtype.ext; show ((b : K) : Ω) * h = g
    rw [hgh]; field_simp
  have e1 : X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) b * X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) h₃ = X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) g₃ := by
    rw [← map_mul, hmul3]
  have e2 : ϑ (ofBaseField Z (b : K)) * ϑ (ofBaseField Z hK) = ϑ (ofBaseField Z gK) := by rw [← map_mul, hmulL]
  have eh' : ϑ (ofBaseField Z hK) = X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) h₃ := eh
  have eg' : ϑ (ofBaseField Z gK) = X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) g₃ := eg
  rw [← eh', ← eg', ← e2] at e1
  exact (mul_right_cancel₀ ehne e1).symm

theorem norm_fourthPointMap_pointAtParameter_sub_lt_one (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1)
    (b : centerSubring X.C₃) : ‖X.T₄ (pointAtParameter Y w) b - ((b : K) : Ω)‖ < 1 ∧ ‖X.T₄ (pointAtParameter Y w) b‖ ≤ 1 := by
  have := hc; have := hΩ
  let b' : centerSubring X.C₄ := ⟨b, X.h₄.le.1.1 b.2⟩
  have hf := X.h₄.hf b b' rfl
  have h := IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hf (pointAtParameter Y w) (isAdmissible_pointAtParameter hw)
  have e : pointAtParameter Y w (MvPolynomial.C b') = ((b : K) : Ω) := by
    simp only [pointAtParameter, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C]; rfl
  rw [e] at h
  exact h

theorem norm_fourthPointMap_constantsAtRatio_sub_lt_one (hB : IsLargeHahnField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) {Z : GaussExtension Y} {j : Fin Z.m}
    (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k) (b : centerSubring X.C₃) :
    ‖X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) b - ((b : K) : Ω)‖ < 1 ∧ ‖X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) b‖ ≤ 1 :=
  norm_fourthPointMap_pointAtParameter_sub_lt_one hc hΩ (norm_constantsAtRatio_le_one hB Z hj c) b

end PushedChartHenselizationContains
end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
