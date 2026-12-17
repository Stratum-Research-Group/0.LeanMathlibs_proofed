import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.FourthChartPoint
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace RationalRankCharts
namespace ProductChartMemLocalHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem firstChart_localRing_le_thirdChart : X.C₁.R ≤ X.C₃.R := fun _ h => (X.h₃ true).le.1.1 ((X.h₂ true).le.1.1 h)

theorem ofBase_ne_zero (Z : LaterGaussExtension Y) {z : K} (hz : z ≠ 0) : ofBase Z z ≠ 0 := by
  intro h; apply hz
  have : ((ofBase Z z : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : Ω) = 0 := by rw [h]; rfl
  exact Subtype.ext this

noncomputable def elemParam (Y : PushedValuation X) (w : Fin X.e → Ω) : Fin X.e → Ω := fun i => w i / Y.u

noncomputable def fourthChartPointOfElems (Y : PushedValuation X) (w : Fin X.e → Ω) : MvPolynomial (Fin X.e) (chartSubring X.C₄) →+* Ω :=
  Desingularization.HenselianFunctions.evalPoint (fourthChartIdPoint X) fun i => fourthChartIdPoint X X.ν₄ * elemParam Y w i

theorem norm_elemParam_le_parameterNorm_inv {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1) (i : Fin X.e) : ‖elemParam Y w i‖ ≤ (Y.ru : ℝ)⁻¹ := by
  simp only [elemParam, norm_div, norm_parameter]
  exact div_le_of_le_mul₀ (NNReal.coe_nonneg _) (by positivity)
    (by rw [inv_mul_cancel₀ (by exact_mod_cast (ne_of_gt Y.ru_pos))]; exact hw i)

theorem nnnorm_elemParam_le_radius {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1) (i : Fin X.e) : ‖elemParam Y w i‖₊ ≤ X.ρ := by
  have := (norm_elemParam_le_parameterNorm_inv (Y := Y) hw i).trans (parameterNorm_inv_le_radius Y)
  exact_mod_cast this

theorem norm_mul_elemParam_le_one {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1) (i : Fin X.e) {ν : Ω} (hν : X.ρ * ‖ν‖₊ ≤ 1) :
    ‖ν * elemParam Y w i‖ ≤ 1 := by
  rw [norm_mul]
  have h1 : ‖elemParam Y w i‖ ≤ X.ρ := (norm_elemParam_le_parameterNorm_inv hw i).trans (parameterNorm_inv_le_radius Y)
  have h2 : (X.ρ : ℝ) * ‖ν‖ ≤ 1 := by exact_mod_cast hν
  calc ‖ν‖ * ‖elemParam Y w i‖ ≤ ‖ν‖ * X.ρ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = X.ρ * ‖ν‖ := mul_comm _ _
    _ ≤ 1 := h2

theorem isAdmissible_maximalIdealMvPolynomial_fourthChartPointOfElems {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₄) X.e) (fourthChartPointOfElems Y w) := by
  refine HenselianExtensionMap.isAdmissible_evalPoint_of_norm_le_one (chartSubring X.C₄) (fourthChartIdPoint X) (fun r => ⟨norm_fourthChartIdPoint_le_one r, fun h => ?_⟩) _ (fun i => ?_)
  · have : normValuation Ω (((r : K) : Ω)) < 1 := h
    rw [normValuation_apply] at this
    exact_mod_cast this
  · exact norm_mul_elemParam_le_one hw i X.ν_le.2.2

theorem fourthChartPoint_eq_fourthChartPointOfElems (c : Fin X.e → k) : fourthChartPoint Y c = fourthChartPointOfElems Y (fun i => algebraMap k Ω (c i)) := rfl

theorem norm_aeval_le_one (hB : LargeField k Ω) {ω : Ω} (hω : ‖ω‖ ≤ 1) (g : Polynomial k) :
    ‖Polynomial.aeval ω g‖ ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [Algebra.smul_def, norm_mul, norm_pow]
  exact mul_le_one₀ (norm_algebraMap_le_one hB _) (by positivity) (pow_le_one₀ (norm_nonneg _) hω)

theorem norm_polynomialConstants_le_one (hB : LargeField k Ω) (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (i : Fin X.e) : ‖polynomialConstants Z j c i‖ ≤ 1 := by
  refine norm_aeval_le_one hB ?_ (c i)
  have hb : ‖Z.b j‖₊ = Z.r j := Z.gauss.1 j
  have hu : ‖Y.u‖ = Y.ru := norm_parameter Y
  have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
  rw [norm_div, hu, ← coe_nnnorm, hb, hj, div_self hr.ne']

theorem specializationMap_ofBase_eq_fourthExtensionMap (hB : LargeField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.PerfectBaseField k)
    {Z : LaterGaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
    {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} (hϑ : IsSpecializationMap Z j c ϑ)
    (b : chartSubring X.C₁) (b₃ : chartSubring X.C₃) (hbb : (b : K) = b₃) : ϑ (ofBase Z (b : K)) = X.T₄ (fourthChartPointOfElems Y (polynomialConstants Z j c)) b₃ := by
  let π₂ : chartSubring X.C₂ →+* Ω := K.val.toRingHom.comp (chartSubring X.C₂).subtype
  have hw := norm_polynomialConstants_le_one hB Z hj c
  have h1 := hϑ.1 π₂ (fun _ => rfl) b (ofBase Z (b : K)) rfl
  have h2 := towerExtensionCompatible (X := X) hB hc hΩ hk (fourthChartIdPoint X) isAdmissible_span_norm_lt_one_fourthChartIdPoint π₂
    (fun b b' h => by show ((b : K) : Ω) = ((b' : K) : Ω); rw [h]) (elemParam Y (polynomialConstants Z j c)) (nnnorm_elemParam_le_radius hw)
    (fun i => norm_mul_elemParam_le_one hw i X.ν_le.2.2) b b₃ hbb
  rw [h1]; exact h2

theorem specializationMap_apply_eq_fourthExtensionMap (hB : LargeField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.PerfectBaseField k)
    {Z : LaterGaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
    {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} (hϑ : IsSpecializationMap Z j c ϑ)
    (b : chartSubring X.C₃) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) = ((b : K) : Ω)) :
    ϑ f = X.T₄ (fourthChartPointOfElems Y (polynomialConstants Z j c)) b := by
  obtain ⟨B, hB1, hRB⟩ := X.C₁.aff
  have hBR : ∀ g ∈ B, g ∈ X.C₁.R := fun g hg => by
    rw [← SetLike.mem_coe, hRB]; exact ⟨g, hg, 1, one_mem _, map_one _, (div_one g).symm⟩
  have hBK : ∀ g ∈ B, g ∈ K := fun g hg => (hB1.2.2 g).2 ⟨g, hg, 1, one_mem _, (div_one g).symm⟩
  obtain ⟨g, hg, h, hh, hgh⟩ := (hB1.2.2 ((b : K) : Ω)).1 (b : K).2
  have hfb : f = ofBase Z (b : K) := Subtype.ext hf
  subst hfb
  by_cases h0 : h = 0
  · have hb0 : (b : K) = 0 := by
      apply Subtype.ext; show ((b : K) : Ω) = 0; rw [hgh, h0, div_zero]
    have hb0' : b = 0 := Subtype.ext hb0
    subst hb0'
    have : ofBase Z ((0 : chartSubring X.C₃) : K) = 0 := Subtype.ext (by rfl)
    rw [this, map_zero, map_zero]
  let gK : K := ⟨g, hBK g hg⟩
  let hK : K := ⟨h, hBK h hh⟩
  let g₁ : chartSubring X.C₁ := ⟨gK, hBR g hg⟩
  let h₁ : chartSubring X.C₁ := ⟨hK, hBR h hh⟩
  let g₃ : chartSubring X.C₃ := ⟨gK, firstChart_localRing_le_thirdChart (hBR g hg)⟩
  let h₃ : chartSubring X.C₃ := ⟨hK, firstChart_localRing_le_thirdChart (hBR h hh)⟩
  have eg := specializationMap_ofBase_eq_fourthExtensionMap hB hc hΩ hk hj hϑ g₁ g₃ rfl
  have eh := specializationMap_ofBase_eq_fourthExtensionMap hB hc hΩ hk hj hϑ h₁ h₃ rfl
  have hK0 : hK ≠ 0 := fun e => h0 (congrArg Subtype.val e)
  have ehne : ϑ (ofBase Z hK) ≠ 0 := by
    intro e; exact ofBase_ne_zero Z hK0 ((map_eq_zero_iff ϑ ϑ.toRingHom.injective).1 e)
  have hmul3 : b * h₃ = g₃ := by
    apply Subtype.ext; apply Subtype.ext
    show ((b : K) : Ω) * h = g
    rw [hgh]; field_simp
  have hmulL : ofBase Z (b : K) * ofBase Z hK = ofBase Z gK := by
    apply Subtype.ext; show ((b : K) : Ω) * h = g
    rw [hgh]; field_simp
  have e1 : X.T₄ (fourthChartPointOfElems Y (polynomialConstants Z j c)) b * X.T₄ (fourthChartPointOfElems Y (polynomialConstants Z j c)) h₃ = X.T₄ (fourthChartPointOfElems Y (polynomialConstants Z j c)) g₃ := by
    rw [← map_mul, hmul3]
  have e2 : ϑ (ofBase Z (b : K)) * ϑ (ofBase Z hK) = ϑ (ofBase Z gK) := by rw [← map_mul, hmulL]
  have eh' : ϑ (ofBase Z hK) = X.T₄ (fourthChartPointOfElems Y (polynomialConstants Z j c)) h₃ := eh
  have eg' : ϑ (ofBase Z gK) = X.T₄ (fourthChartPointOfElems Y (polynomialConstants Z j c)) g₃ := eg
  rw [← eh', ← eg', ← e2] at e1
  exact (mul_right_cancel₀ ehne e1).symm

theorem norm_fourthExtensionMap_ofElems_sub_lt_one (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1)
    (b : chartSubring X.C₃) : ‖X.T₄ (fourthChartPointOfElems Y w) b - ((b : K) : Ω)‖ < 1 ∧ ‖X.T₄ (fourthChartPointOfElems Y w) b‖ ≤ 1 := by
  have := hc; have := hΩ
  let b' : chartSubring X.C₄ := ⟨b, X.h₄.le.1.1 b.2⟩
  have hf := X.h₄.hf b b' rfl
  have h := (Desingularization.HenselianFunctions.henselian_function_axioms.2.1 (MvPolynomial (Fin X.e) (chartSubring X.C₄)) Ω
    (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₄) X.e)).2.2.2.2.1 _ _ hf (fourthChartPointOfElems Y w) (isAdmissible_maximalIdealMvPolynomial_fourthChartPointOfElems hw)
  have e : fourthChartPointOfElems Y w (MvPolynomial.C b') = ((b : K) : Ω) := by
    simp only [fourthChartPointOfElems, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C]; rfl
  rw [e] at h
  exact h

theorem norm_fourthExtensionMap_polynomialConstants_sub_lt_one (hB : LargeField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) {Z : LaterGaussExtension Y} {j : Fin Z.m}
    (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k) (b : chartSubring X.C₃) :
    ‖X.T₄ (fourthChartPointOfElems Y (polynomialConstants Z j c)) b - ((b : K) : Ω)‖ < 1 ∧ ‖X.T₄ (fourthChartPointOfElems Y (polynomialConstants Z j c)) b‖ ≤ 1 :=
  norm_fourthExtensionMap_ofElems_sub_lt_one hc hΩ (norm_polynomialConstants_le_one hB Z hj c) b

end ProductChartMemLocalHenselization
end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
