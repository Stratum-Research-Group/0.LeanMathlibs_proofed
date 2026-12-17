import Desingularization.LogResolution.StableChartRefinement.AdjoinImageGenerators
import Desingularization.LogResolution.StableChartRefinement.ChartAtlasPoints
import Desingularization.LogResolution.StableChartRefinement.ChartGenerators
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
namespace PointEvaluation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def centerRingEmbedding (X : ChartTower p K a FF ℓA) : centerSubring X.C₄ →+* Ω := K.val.toRingHom.comp (centerSubring X.C₄).subtype

noncomputable def paramDivOfScalars (Y : PushedValuationWithFamilies X) (c : Fin X.e → k) : Fin X.e → Ω := fun i => algebraMap k Ω (c i) / Y.u

noncomputable def pointEvalOfScalars (Y : PushedValuationWithFamilies X) (c : Fin X.e → k) : MvPolynomial (Fin X.e) (centerSubring X.C₄) →+* Ω :=
  Desingularization.HenselianFunctions.evalPoint (centerRingEmbedding X) fun i => centerRingEmbedding X X.ν₄ * paramDivOfScalars Y c i

def toAdjoinParamAndTuple (Z : GaussExtension Y) (z : K) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  ⟨(z : Ω), (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) ((le_sup_left : K ≤ adjoinTuple K ![Y.u]) z.2)⟩

theorem norm_algebraMap_le_one (hB : IsLargeHahnField k Ω) (c : k) : ‖algebraMap k Ω c‖ ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (hB.triv c hc).le

theorem norm_gaussVariable (Y : PushedValuationWithFamilies X) : ‖Y.u‖ = Y.ru := by
  have h := normValuation_gaussVariable Y
  rw [normValuation_apply] at h
  rw [← coe_nnnorm, h]

theorem inv_gaussRadius_le_radius (Y : PushedValuationWithFamilies X) : (Y.ru : ℝ)⁻¹ ≤ X.ρ := by
  have h := Y.ru_gt
  have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
  rw [inv_le_iff_one_le_mul₀ hr]
  exact_mod_cast h.le

theorem norm_centerRingEmbedding_le_one (r : centerSubring X.C₄) : ‖centerRingEmbedding X r‖ ≤ 1 := by
  have h1 : ‖((r : K) : Ω)‖₊ ≤ 1 := X.C₄.valuation_le_one r.2
  show ‖((r : K) : Ω)‖ ≤ 1
  exact_mod_cast h1

theorem isAdmissible_span_norm_lt_one_centerRingEmbedding : Desingularization.HenselianFunctions.IsAdmissible (Ideal.span {f : centerSubring X.C₄ | ‖((f : K) : Ω)‖ < 1}) (centerRingEmbedding X) := by
  refine ⟨norm_centerRingEmbedding_le_one, fun z hz => ?_⟩
  refine Submodule.span_induction (fun q hq => hq) ?_ (fun x y _ _ hx hy => ?_) (fun q x _ hx => ?_) hz
  · simp
  · rw [map_add]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  · rw [smul_eq_mul, map_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_centerRingEmbedding_le_one q)) hx

theorem firstChart_centerRing_le_thirdChart : X.C₁.R ≤ X.C₃.R := fun _ h => (X.h₃ true).le.1.1 ((X.h₂ true).le.1.1 h)

theorem toAdjoinParamAndTuple_ne_zero (Z : GaussExtension Y) {z : K} (hz : z ≠ 0) : toAdjoinParamAndTuple Z z ≠ 0 := by
  intro h; apply hz
  have : ((toAdjoinParamAndTuple Z z : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : Ω) = 0 := by rw [h]; rfl
  exact Subtype.ext this

noncomputable def paramDivOfElements (Y : PushedValuationWithFamilies X) (w : Fin X.e → Ω) : Fin X.e → Ω := fun i => w i / Y.u

noncomputable def pointEvalOfElements (Y : PushedValuationWithFamilies X) (w : Fin X.e → Ω) : MvPolynomial (Fin X.e) (centerSubring X.C₄) →+* Ω :=
  Desingularization.HenselianFunctions.evalPoint (centerRingEmbedding X) fun i => centerRingEmbedding X X.ν₄ * paramDivOfElements Y w i

theorem norm_paramDivOfElements_le_inv_gaussRadius {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1) (i : Fin X.e) : ‖paramDivOfElements Y w i‖ ≤ (Y.ru : ℝ)⁻¹ := by
  simp only [paramDivOfElements, norm_div, norm_gaussVariable]
  exact div_le_of_le_mul₀ (NNReal.coe_nonneg _) (by positivity)
    (by rw [inv_mul_cancel₀ (by exact_mod_cast (ne_of_gt Y.ru_pos))]; exact hw i)

theorem nnnorm_paramDivOfElements_le_radius {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1) (i : Fin X.e) : ‖paramDivOfElements Y w i‖₊ ≤ X.ρ := by
  have := (norm_paramDivOfElements_le_inv_gaussRadius (Y := Y) hw i).trans (inv_gaussRadius_le_radius Y)
  exact_mod_cast this

theorem norm_mul_paramDivOfElements_le_one {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1) (i : Fin X.e) {ν : Ω} (hν : X.ρ * ‖ν‖₊ ≤ 1) :
    ‖ν * paramDivOfElements Y w i‖ ≤ 1 := by
  rw [norm_mul]
  have h1 : ‖paramDivOfElements Y w i‖ ≤ X.ρ := (norm_paramDivOfElements_le_inv_gaussRadius hw i).trans (inv_gaussRadius_le_radius Y)
  have h2 : (X.ρ : ℝ) * ‖ν‖ ≤ 1 := by exact_mod_cast hν
  calc ‖ν‖ * ‖paramDivOfElements Y w i‖ ≤ ‖ν‖ * X.ρ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = X.ρ * ‖ν‖ := mul_comm _ _
    _ ≤ 1 := h2

theorem isAdmissible_pointEvalOfElements {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₄) X.e) (pointEvalOfElements Y w) := by
  refine PointExtension.isAdmissible_evalPoint_of_norm_le_one (centerSubring X.C₄) (centerRingEmbedding X) (fun r => ⟨norm_centerRingEmbedding_le_one r, fun h => ?_⟩) _ (fun i => ?_)
  · have : normValuation Ω (((r : K) : Ω)) < 1 := h
    rw [normValuation_apply] at this
    exact_mod_cast this
  · exact norm_mul_paramDivOfElements_le_one hw i X.ν_le.2.2

theorem pointEvalOfScalars_eq_pointEvalOfElements (c : Fin X.e → k) : pointEvalOfScalars Y c = pointEvalOfElements Y (fun i => algebraMap k Ω (c i)) := rfl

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

theorem apply_toAdjoinParamAndTuple_eq_fourthPointMap (hB : IsLargeHahnField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.LogResolution.IsPerfectPrimeField k) (hTC : ThetaExtensionsCompatible (X := X))
    {Z : GaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
    {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} (hϑ : IsSpecialisationAt Z j c ϑ)
    (b : centerSubring X.C₁) (b₃ : centerSubring X.C₃) (hbb : (b : K) = b₃) : ϑ (toAdjoinParamAndTuple Z (b : K)) = X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) b₃ := by
  let π₂ : centerSubring X.C₂ →+* Ω := K.val.toRingHom.comp (centerSubring X.C₂).subtype
  have hw := norm_constantsAtRatio_le_one hB Z hj c
  have h1 := hϑ.1 π₂ (fun _ => rfl) b (toAdjoinParamAndTuple Z (b : K)) rfl
  have h2 := hTC hB hc hΩ hk (centerRingEmbedding X) isAdmissible_span_norm_lt_one_centerRingEmbedding π₂
    (fun b b' h => by show ((b : K) : Ω) = ((b' : K) : Ω); rw [h]) (paramDivOfElements Y (constantsAtRatio Z j c)) (nnnorm_paramDivOfElements_le_radius hw)
    (fun i => norm_mul_paramDivOfElements_le_one hw i X.ν_le.2.2) b b₃ hbb
  rw [h1]; exact h2

theorem apply_eq_fourthPointMap_of_isSpecializationAt (hB : IsLargeHahnField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.LogResolution.IsPerfectPrimeField k) (hTC : ThetaExtensionsCompatible (X := X))
    {Z : GaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
    {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} (hϑ : IsSpecialisationAt Z j c ϑ)
    (b : centerSubring X.C₃) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) = ((b : K) : Ω)) :
    ϑ f = X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) b := by
  obtain ⟨κ, B, hB1, hRB⟩ := X.C₁.aff
  have hBR : ∀ g ∈ B, g ∈ X.C₁.R := fun g hg => by
    rw [← SetLike.mem_coe, hRB]; exact ⟨g, hg, 1, one_mem _, map_one _, (div_one g).symm⟩
  have hBK : ∀ g ∈ B, g ∈ K := fun g hg => (hB1.2.2 g).2 ⟨g, hg, 1, one_mem _, (div_one g).symm⟩
  obtain ⟨g, hg, h, hh, hgh⟩ := (hB1.2.2 ((b : K) : Ω)).1 (b : K).2
  have hfb : f = toAdjoinParamAndTuple Z (b : K) := Subtype.ext hf
  subst hfb
  by_cases h0 : h = 0
  · have hb0 : (b : K) = 0 := by
      apply Subtype.ext; show ((b : K) : Ω) = 0; rw [hgh, h0, div_zero]
    have hb0' : b = 0 := Subtype.ext hb0
    subst hb0'
    have : toAdjoinParamAndTuple Z ((0 : centerSubring X.C₃) : K) = 0 := Subtype.ext (by rfl)
    rw [this, map_zero, map_zero]
  let gK : K := ⟨g, hBK g hg⟩
  let hK : K := ⟨h, hBK h hh⟩
  let g₁ : centerSubring X.C₁ := ⟨gK, hBR g hg⟩
  let h₁ : centerSubring X.C₁ := ⟨hK, hBR h hh⟩
  let g₃ : centerSubring X.C₃ := ⟨gK, firstChart_centerRing_le_thirdChart (hBR g hg)⟩
  let h₃ : centerSubring X.C₃ := ⟨hK, firstChart_centerRing_le_thirdChart (hBR h hh)⟩
  have eg := apply_toAdjoinParamAndTuple_eq_fourthPointMap hB hc hΩ hk hTC hj hϑ g₁ g₃ rfl
  have eh := apply_toAdjoinParamAndTuple_eq_fourthPointMap hB hc hΩ hk hTC hj hϑ h₁ h₃ rfl
  have hK0 : hK ≠ 0 := fun e => h0 (congrArg Subtype.val e)
  have ehne : ϑ (toAdjoinParamAndTuple Z hK) ≠ 0 := by
    intro e; exact toAdjoinParamAndTuple_ne_zero Z hK0 ((map_eq_zero_iff ϑ ϑ.toRingHom.injective).1 e)
  have hmul3 : b * h₃ = g₃ := by
    apply Subtype.ext; apply Subtype.ext
    show ((b : K) : Ω) * h = g
    rw [hgh]; field_simp
  have hmulL : toAdjoinParamAndTuple Z (b : K) * toAdjoinParamAndTuple Z hK = toAdjoinParamAndTuple Z gK := by
    apply Subtype.ext; show ((b : K) : Ω) * h = g
    rw [hgh]; field_simp
  have e1 : X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) b * X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) h₃ = X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) g₃ := by
    rw [← map_mul, hmul3]
  have e2 : ϑ (toAdjoinParamAndTuple Z (b : K)) * ϑ (toAdjoinParamAndTuple Z hK) = ϑ (toAdjoinParamAndTuple Z gK) := by rw [← map_mul, hmulL]
  have eh' : ϑ (toAdjoinParamAndTuple Z hK) = X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) h₃ := eh
  have eg' : ϑ (toAdjoinParamAndTuple Z gK) = X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) g₃ := eg
  rw [← eh', ← eg', ← e2] at e1
  exact (mul_right_cancel₀ ehne e1).symm

theorem norm_fourthPointMap_pointEvalOfElements_sub_lt_one (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1)
    (b : centerSubring X.C₃) : ‖X.T₄ (pointEvalOfElements Y w) b - ((b : K) : Ω)‖ < 1 ∧ ‖X.T₄ (pointEvalOfElements Y w) b‖ ≤ 1 := by
  have := hc; have := hΩ
  let b' : centerSubring X.C₄ := ⟨b, X.h₄.le.1.1 b.2⟩
  have hf := X.h₄.hf b b' rfl
  have h := IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hf (pointEvalOfElements Y w) (isAdmissible_pointEvalOfElements hw)
  have e : pointEvalOfElements Y w (MvPolynomial.C b') = ((b : K) : Ω) := by
    simp only [pointEvalOfElements, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C]; rfl
  rw [e] at h
  exact h

theorem norm_fourthPointMap_constantsAtRatio_sub_lt_one (hB : IsLargeHahnField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) {Z : GaussExtension Y} {j : Fin Z.m}
    (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k) (b : centerSubring X.C₃) :
    ‖X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) b - ((b : K) : Ω)‖ < 1 ∧ ‖X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) b‖ ≤ 1 :=
  norm_fourthPointMap_pointEvalOfElements_sub_lt_one hc hΩ (norm_constantsAtRatio_le_one hB Z hj c) b

end PointEvaluation
end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
