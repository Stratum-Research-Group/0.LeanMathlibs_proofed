import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PointChartFourOfConst
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushedChart
namespace MemHenselizationPushedChart
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem firstChart_ring_le_thirdChart_ring : X.C₁.R ≤ X.C₃.R := fun _ h => (X.h₃ true).le.1.1 ((X.h₂ true).le.1.1 h)

theorem toAdjoinField_ne_zero (Z : LaterGaussExtension Y) {z : K} (hz : z ≠ 0) : toAdjoinField Z z ≠ 0 := by
  intro h; apply hz
  have : ((toAdjoinField Z z : adjoinParams (adjoinParams K ![Y.u]) Z.b) : Ω) = 0 := by rw [h]; rfl
  exact Subtype.ext this

noncomputable def paramDivUOfVec (Y : PushedValuationData X) (w : Fin X.e → Ω) : Fin X.e → Ω := fun i => w i / Y.u

noncomputable def pointChartFourOfVec (Y : PushedValuationData X) (w : Fin X.e → Ω) : MvPolynomial (Fin X.e) (chartSubring X.C₄) →+* Ω :=
  evalPoint (identityPointChartFour X) fun i => identityPointChartFour X X.ν₄ * paramDivUOfVec Y w i

theorem norm_paramDivUOfVec_le_inv_distinguishedRadius {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1) (i : Fin X.e) : ‖paramDivUOfVec Y w i‖ ≤ (Y.ru : ℝ)⁻¹ := by
  simp only [paramDivUOfVec, norm_div, norm_distinguishedVar]
  exact div_le_of_le_mul₀ (NNReal.coe_nonneg _) (by positivity)
    (by rw [inv_mul_cancel₀ (by exact_mod_cast (ne_of_gt Y.ru_pos))]; exact hw i)

theorem nnnorm_paramDivUOfVec_le_radius {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1) (i : Fin X.e) : ‖paramDivUOfVec Y w i‖₊ ≤ X.ρ := by
  have := (norm_paramDivUOfVec_le_inv_distinguishedRadius (Y := Y) hw i).trans (inv_distinguishedRadius_le_radius Y)
  exact_mod_cast this

theorem norm_mul_paramDivUOfVec_le_one {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1) (i : Fin X.e) {ν : Ω} (hν : X.ρ * ‖ν‖₊ ≤ 1) :
    ‖ν * paramDivUOfVec Y w i‖ ≤ 1 := by
  rw [norm_mul]
  have h1 : ‖paramDivUOfVec Y w i‖ ≤ X.ρ := (norm_paramDivUOfVec_le_inv_distinguishedRadius hw i).trans (inv_distinguishedRadius_le_radius Y)
  have h2 : (X.ρ : ℝ) * ‖ν‖ ≤ 1 := by exact_mod_cast hν
  calc ‖ν‖ * ‖paramDivUOfVec Y w i‖ ≤ ‖ν‖ * X.ρ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = X.ρ * ‖ν‖ := mul_comm _ _
    _ ≤ 1 := h2

theorem isAdmissiblePoint_pointChartFourOfVec {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1) :
    IsAdmissiblePoint (extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring X.C₄) X.e) (pointChartFourOfVec Y w) := by
  refine ExtensionTransfer.isAdmissiblePoint_evalPoint_of_norm_le_one (chartSubring X.C₄) (identityPointChartFour X) (fun r => ⟨norm_identityPointChartFour_le_one r, fun h => ?_⟩) _ (fun i => ?_)
  · have : normValuation Ω (((r : K) : Ω)) < 1 := h
    rw [normValuation_apply] at this
    exact_mod_cast this
  · exact norm_mul_paramDivUOfVec_le_one hw i X.ν_le.2.2

theorem pointChartFourOfConst_eq_pointChartFourOfVec (c : Fin X.e → k) : pointChartFourOfConst Y c = pointChartFourOfVec Y (fun i => algebraMap k Ω (c i)) := rfl

theorem norm_aeval_le_one_of_norm_coeff_le_one {ω : Ω} (hω : ‖ω‖ ≤ 1) (g : Polynomial k) (hg : ∀ n, ‖algebraMap k Ω (g.coeff n)‖ ≤ 1) :
    ‖Polynomial.aeval ω g‖ ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [Algebra.smul_def, norm_mul, norm_pow]
  exact mul_le_one₀ (hg _) (by positivity) (pow_le_one₀ (norm_nonneg _) hω)

theorem norm_evalConstantsAtRatio_le_one (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (hc1 : ∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) (i : Fin X.e) : ‖evalConstantsAtRatio Z j c i‖ ≤ 1 := by
  refine norm_aeval_le_one_of_norm_coeff_le_one ?_ (c i) (hc1 i)
  have hb : ‖Z.b j‖₊ = Z.r j := Z.gauss.1 j
  have hu : ‖Y.u‖ = Y.ru := norm_distinguishedVar Y
  have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
  rw [norm_div, hu, ← coe_nnnorm, hb, hj, div_self hr.ne']

theorem specialization_toAdjoinField_eq_fourthExtension (hB : IsLargeExtension k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k)
    {Z : LaterGaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
    {ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω} (hϑ : IsSpecialization Z j c ϑ)
    (b : chartSubring X.C₁) (b₃ : chartSubring X.C₃) (hbb : (b : K) = b₃) : ϑ (toAdjoinField Z (b : K)) = X.T₄ (pointChartFourOfVec Y (evalConstantsAtRatio Z j c)) b₃ := by
  let π₂ : chartSubring X.C₂ →+* Ω := K.val.toRingHom.comp (chartSubring X.C₂).subtype
  have hw := norm_evalConstantsAtRatio_le_one Z hj c hϑ.1
  have h1 := hϑ.2.2.1 π₂ (fun _ => rfl) b (toAdjoinField Z (b : K)) rfl
  have h2 := extensionsCompatible (X := X) hB hc hΩ hk (identityPointChartFour X) isAdmissiblePoint_identityPointChartFour π₂
    (fun b b' h => by show ((b : K) : Ω) = ((b' : K) : Ω); rw [h]) (paramDivUOfVec Y (evalConstantsAtRatio Z j c)) (nnnorm_paramDivUOfVec_le_radius hw)
    (fun i => norm_mul_paramDivUOfVec_le_one hw i X.ν_le.2.2) b b₃ hbb
  rw [h1]; exact h2

theorem specialization_apply_eq_fourthExtension (hB : IsLargeExtension k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k)
    {Z : LaterGaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
    {ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω} (hϑ : IsSpecialization Z j c ϑ)
    (b : chartSubring X.C₃) (f : adjoinParams (adjoinParams K ![Y.u]) Z.b) (hf : (f : Ω) = ((b : K) : Ω)) :
    ϑ f = X.T₄ (pointChartFourOfVec Y (evalConstantsAtRatio Z j c)) b := by
  obtain ⟨B, hB1, hRB⟩ := X.C₁.aff
  have hBR : ∀ g ∈ B, g ∈ X.C₁.R := fun g hg => by
    rw [← SetLike.mem_coe, hRB]; exact ⟨g, hg, 1, one_mem _, map_one _, (div_one g).symm⟩
  have hBK : ∀ g ∈ B, g ∈ K := fun g hg => (hB1.2.2 g).2 ⟨g, hg, 1, one_mem _, (div_one g).symm⟩
  obtain ⟨g, hg, h, hh, hgh⟩ := (hB1.2.2 ((b : K) : Ω)).1 (b : K).2
  have hfb : f = toAdjoinField Z (b : K) := Subtype.ext hf
  subst hfb
  by_cases h0 : h = 0
  · have hb0 : (b : K) = 0 := by
      apply Subtype.ext; show ((b : K) : Ω) = 0; rw [hgh, h0, div_zero]
    have hb0' : b = 0 := Subtype.ext hb0
    subst hb0'
    have : toAdjoinField Z ((0 : chartSubring X.C₃) : K) = 0 := Subtype.ext (by rfl)
    rw [this, map_zero, map_zero]
  let gK : K := ⟨g, hBK g hg⟩
  let hK : K := ⟨h, hBK h hh⟩
  let g₁ : chartSubring X.C₁ := ⟨gK, hBR g hg⟩
  let h₁ : chartSubring X.C₁ := ⟨hK, hBR h hh⟩
  let g₃ : chartSubring X.C₃ := ⟨gK, firstChart_ring_le_thirdChart_ring (hBR g hg)⟩
  let h₃ : chartSubring X.C₃ := ⟨hK, firstChart_ring_le_thirdChart_ring (hBR h hh)⟩
  have eg := specialization_toAdjoinField_eq_fourthExtension hB hc hΩ hk hj hϑ g₁ g₃ rfl
  have eh := specialization_toAdjoinField_eq_fourthExtension hB hc hΩ hk hj hϑ h₁ h₃ rfl
  have hK0 : hK ≠ 0 := fun e => h0 (congrArg Subtype.val e)
  have ehne : ϑ (toAdjoinField Z hK) ≠ 0 := by
    intro e; exact toAdjoinField_ne_zero Z hK0 ((map_eq_zero_iff ϑ ϑ.toRingHom.injective).1 e)
  have hmul3 : b * h₃ = g₃ := by
    apply Subtype.ext; apply Subtype.ext
    show ((b : K) : Ω) * h = g
    rw [hgh]; field_simp
  have hmulL : toAdjoinField Z (b : K) * toAdjoinField Z hK = toAdjoinField Z gK := by
    apply Subtype.ext; show ((b : K) : Ω) * h = g
    rw [hgh]; field_simp
  have e1 : X.T₄ (pointChartFourOfVec Y (evalConstantsAtRatio Z j c)) b * X.T₄ (pointChartFourOfVec Y (evalConstantsAtRatio Z j c)) h₃ = X.T₄ (pointChartFourOfVec Y (evalConstantsAtRatio Z j c)) g₃ := by
    rw [← map_mul, hmul3]
  have e2 : ϑ (toAdjoinField Z (b : K)) * ϑ (toAdjoinField Z hK) = ϑ (toAdjoinField Z gK) := by rw [← map_mul, hmulL]
  have eh' : ϑ (toAdjoinField Z hK) = X.T₄ (pointChartFourOfVec Y (evalConstantsAtRatio Z j c)) h₃ := eh
  have eg' : ϑ (toAdjoinField Z gK) = X.T₄ (pointChartFourOfVec Y (evalConstantsAtRatio Z j c)) g₃ := eg
  rw [← eh', ← eg', ← e2] at e1
  exact (mul_right_cancel₀ ehne e1).symm

theorem norm_fourthExtension_pointChartFourOfVec_sub_lt_one (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1)
    (b : chartSubring X.C₃) : ‖X.T₄ (pointChartFourOfVec Y w) b - ((b : K) : Ω)‖ < 1 ∧ ‖X.T₄ (pointChartFourOfVec Y w) b‖ ≤ 1 := by
  have := hc; have := hΩ
  let b' : chartSubring X.C₄ := ⟨b, X.h₄.le.1.1 b.2⟩
  have hf := X.h₄.hf b b' rfl
  have h := (henselianFunction_properties.2.1 (MvPolynomial (Fin X.e) (chartSubring X.C₄)) Ω
    (extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring X.C₄) X.e)).2.2.2.2.1 _ _ hf (pointChartFourOfVec Y w) (isAdmissiblePoint_pointChartFourOfVec hw)
  have e : pointChartFourOfVec Y w (MvPolynomial.C b') = ((b : K) : Ω) := by
    simp only [pointChartFourOfVec, evalPoint, MvPolynomial.eval₂Hom_C]; rfl
  rw [e] at h
  exact h

theorem norm_fourthExtension_evalConstantsAtRatio_sub_lt_one (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) {Z : LaterGaussExtension Y} {j : Fin Z.m}
    (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k) (hc1 : ∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) (b : chartSubring X.C₃) :
    ‖X.T₄ (pointChartFourOfVec Y (evalConstantsAtRatio Z j c)) b - ((b : K) : Ω)‖ < 1 ∧ ‖X.T₄ (pointChartFourOfVec Y (evalConstantsAtRatio Z j c)) b‖ ≤ 1 :=
  norm_fourthExtension_pointChartFourOfVec_sub_lt_one hc hΩ (norm_evalConstantsAtRatio_le_one Z hj c hc1) b

end MemHenselizationPushedChart
end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
