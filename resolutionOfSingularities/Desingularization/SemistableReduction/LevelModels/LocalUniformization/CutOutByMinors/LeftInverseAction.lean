import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartPointConjugation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AtlasPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleIsometry
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FieldRangeRestrict
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TranscendenceDegree
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.IsometricShift
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NormCompatiblePointProductChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartRingNorms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleOfNear
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussPointsOfLargeExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LeftInverseAction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1}

def IsLeftInverseAction (X : ChartTower p K a FF ℓA) : Prop := ∀ P : K →ₐ[k] Ω, IsIsometricPoint (restrictValuation (normValuation Ω) K) P →
  ∀ s : Fin X.e → Ω, (∀ i, ‖s i‖ ≤ 1) → X.Θi.act (X.Θ.act P s) s = P

theorem isGaussTuple_of_fieldRange_le (Q : K →ₐ[k] Ω) (M : IntermediateField k Ω) (hQM : Q.fieldRange ≤ M) {x : Fin N → Ω}
    {r : Fin N → ℝ≥0} (hG : IsGaussTuple (normValuation Ω) M.val x r) : IsGaussTuple (normValuation Ω) Q x r := by
  let f : K →+* M :=
    { toFun := fun z => ⟨Q z, hQM ⟨z, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := by intros; ext; simp
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  refine ⟨hG.1, fun q d => ?_⟩
  have h1 := hG.2 (MvPolynomial.map f q) d
  rw [coeff_map, eval₂_map] at h1
  exact h1

theorem norm_apply_eq_of_isIsometricPoint {P : K →ₐ[k] Ω} (hP : IsIsometricPoint (restrictValuation (normValuation Ω) K) P) (z : K) : ‖P z‖ = ‖(z : Ω)‖ := by
  have := hP z; rw [ExistsGradedTrivialExtension.restrictValuation_normValuation_apply] at this; exact congrArg (fun r : ℝ≥0 => (r : ℝ)) this

theorem isCentredPoint_comp_algEquiv_of_norm_eq (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) {r : ℕ} (x : Fin r → Ω) (hB : IsCentredPoint B x B.val) (ι : Ω ≃ₐ[k] Ω)
    (hι : ∀ z, ‖ι z‖ = ‖z‖) : IsCentredPoint B x (((ι : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp B.val) := by
  have e : ∀ f : B, ‖(((ι : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp B.val) f‖ = ‖(f : Ω)‖ := fun f => hι _
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · rw [e]; exact hB.1 f
  · rw [e]; exact hB.2 i f hf

variable {X : ChartTower p K a FF ℓA}

theorem isLeftInverseAction_of_isGaussTuple (hB : IsLargeExtension k Ω) (hK : IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K)) (hga : IsGaussTuple (normValuation Ω) K.val a 1)
    [CompleteSpace Ω] [IsAlgClosed Ω] : IsLeftInverseAction X := by
  intro P hP s hs
  set P' := X.Θ.act P s with hP'def
  have hP' : IsIsometricPoint (restrictValuation (normValuation Ω) K) P' := ExtensionTransfer.isIsometricPoint_act X.Θ hP hs
  have htrK : Algebra.trdeg k K < Cardinal.aleph0 := PushedEmbedding.trdeg_finite X
  have hM : Algebra.trdeg k P.fieldRange < Cardinal.aleph0 := by rw [JacobianBound.trdeg_fieldRange]; exact htrK
  have hL := PushedEmbedding.trdeg_sup_finite_of_fg P.fieldRange P'.fieldRange hM (PushedEmbedding.fieldRange_fg_of_essFiniteType P' hK.1)
  obtain ⟨α, hα⟩ := hB.gauss _ hL N 1 (fun _ => one_pos)
  have hα1 : IsGaussTuple (normValuation Ω) P α 1 := isGaussTuple_of_fieldRange_le P _ le_sup_left hα
  have hα2 : IsGaussTuple (normValuation Ω) P' α 1 := isGaussTuple_of_fieldRange_le P' _ le_sup_right hα
  obtain ⟨ι₁, hι₁, hι₁K, hι₁a⟩ := BallDynamics.GenericPush.exists_isometry_extending_isGaussTuple hB htrK P (norm_apply_eq_of_isIsometricPoint hP) a α hga hα1
  obtain ⟨ι₂, hι₂, hι₂K, hι₂a⟩ := BallDynamics.GenericPush.exists_isometry_extending_isGaussTuple hB htrK P' (norm_apply_eq_of_isIsometricPoint hP') a α hga hα2
  have hid := CompatibleFamilies.UniformlyCloseInHahnField.isCentredPoint_productChartRing_val (X := X) hga
  obtain ⟨π, hπv, hπ⟩ : ∃ π : productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, (∀ z, π z = ι₁ (z : Ω)) ∧ IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π :=
    ⟨_, fun _ => rfl, isCentredPoint_comp_algEquiv_of_norm_eq _ _ hid ι₁ hι₁⟩
  obtain ⟨π', hπ'v, hπ'⟩ : ∃ π : productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, (∀ z, π z = ι₂ (z : Ω)) ∧ IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π :=
    ⟨_, fun _ => rfl, isCentredPoint_comp_algEquiv_of_norm_eq _ _ hid ι₂ hι₂⟩
  have hRa : productChartRing X.C₁ a ≤ productChartRing X.C₂ a := CompatibleFamilies.UniformlyCloseInHahnField.productChartRing_mono (X.h₂ true).le.1.1
  have h₁ : X.C₁.R ≤ productChartRing X.C₁ a := CompatibleFamilies.UniformlyCloseInHahnField.ring_le_productChartRing X.C₁
  have h₂ : X.C₂.R ≤ productChartRing X.C₂ a := CompatibleFamilies.UniformlyCloseInHahnField.ring_le_productChartRing X.C₂
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = π.comp (Subalgebra.inclusion hRa) := ⟨_, rfl⟩
  have hQv : ∀ f, Q f = ι₁ (f : Ω) := fun f => by
    rw [hQdef, AlgHom.comp_apply, hπv, Subalgebra.coe_inclusion]
  have hπ'i : ∀ f, (π'.comp (Subalgebra.inclusion hRa)) f = ι₂ (f : Ω) := fun f => by
    rw [AlgHom.comp_apply, hπ'v, Subalgebra.coe_inclusion]
  have hQ6 : Q ∈ X.Lev 6 := hQdef ▸ X.lev_top hRa π hπ
  have hQ2 : Q ∈ X.Lev 2 := CompatibleFamilies.UniformlyCloseInHahnField.level_antitone X (by norm_num) hQ6
  have hQ1 : Q ∈ X.Lev 1 := CompatibleFamilies.UniformlyCloseInHahnField.level_antitone X (by norm_num) hQ6
  have hsρ : ∀ i, ‖s i‖₊ ≤ X.ρ := fun i => (by exact_mod_cast hs i : ‖s i‖₊ ≤ 1).trans X.ρ_gt.le
  have hto : restrictToChartRing X.C₂ h₂ π = restrictPoint P (chartSubring X.C₂) := RingHom.ext fun b => (hπv _).trans (hι₁K (b : K))
  have hto' : restrictToChartRing X.C₂ h₂ π' = restrictPoint P' (chartSubring X.C₂) := RingHom.ext fun b => (hπ'v _).trans (hι₂K (b : K))
  have e1 := (X.mΘ_eq hRa h₁ h₂ π hπ).1 true s hsρ
  rw [hto, ← hQdef] at e1
  have e1' : restrictToChartRing X.C₁ h₁ (X.mΘ true s Q) = restrictPoint P' (chartSubring X.C₁) := by
    rw [e1]; exact (X.h₂ true).act P s hP hs
  have hQ1' : X.mΘ true s Q = π'.comp (Subalgebra.inclusion hRa) := by
    refine BallDynamics.Specialization.PushMapsBall.BallPointExtension.productChartRing_algHom_ext X.C₁ _ _ (fun f hf => ?_) (fun i f hf => ?_) (fun f hf => ?_)
    · have := congrArg (fun g => g ⟨⟨(f : Ω), X.C₁.mem_field_of_mem_ring hf⟩, hf⟩) e1'
      exact this.trans ((hπ'i f).trans (hι₂K ⟨(f : Ω), X.C₁.mem_field_of_mem_ring hf⟩)).symm
    · rw [(X.map_apply_eq_of_eq_param Q hQ1 i f hf).1 true s hsρ, hQv, hπ'i, hf, hι₁a, hι₂a]
    · rw [hπ'i]
      intro h0
      have := hι₂ (f : Ω)
      rw [h0, norm_zero, hf] at this
      exact zero_ne_one this
  have hinv : X.mΘ false s (X.mΘ true s Q) = Q := (X.m_inv Q hQ2 true).1 s hsρ
  rw [hQ1'] at hinv
  have e2 := (X.mΘ_eq hRa h₁ h₂ π' hπ').1 false s hsρ
  rw [hto', hinv] at e2
  replace e2 : restrictToChartRing X.C₁ h₁ Q = restrictPoint ((if false = true then X.Θ else X.Θi).act P' s) (chartSubring X.C₁) :=
    e2.trans ((X.h₂ false).act P' s hP' hs)
  have hC1 : ∀ b : chartSubring X.C₁, (if false = true then X.Θ else X.Θi).act P' s (b : K) = P (b : K) := by
    intro b
    have h3 := congrArg (fun g => g b) e2
    exact h3.symm.trans ((hQv _).trans (hι₁K (b : K)))
  simp only [if_neg Bool.false_ne_true] at hC1
  ext f
  obtain ⟨g, h, rfl⟩ := CompatibleFamilies.ThetaPushOnChart.exists_eq_div_chartSubring X.C₁ f
  rw [map_div₀, map_div₀, hC1, hC1]

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LeftInverseAction
