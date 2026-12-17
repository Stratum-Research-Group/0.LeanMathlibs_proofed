import Desingularization.SemistableReduction.StableCharts.UnitBallDynamics
import Desingularization.SemistableReduction.StableCharts.CenteredPoints
import Desingularization.SemistableReduction.StableCharts.GaussTupleIsometry
import Desingularization.SemistableReduction.StableCharts.FieldRangeOfGaussTuple
import Desingularization.SemistableReduction.StableCharts.AdjoinTupleTranscendenceDegree
import Desingularization.SemistableReduction.StableCharts.AppendSlope
import Desingularization.SemistableReduction.StableCharts.NormPreservingGaussPointDef
import Desingularization.SemistableReduction.StableCharts.UnitBallProductChart
import Desingularization.SemistableReduction.StableCharts.NearExtensionGaussTuple
import Desingularization.SemistableReduction.StableCharts.GaussPointsOverValuation
open IntermediateField MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.SingularLocusIdeals.InverseLaw
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1}

def InverseLaw (X : ChartTowerData p K a FF ℓA) : Prop := ∀ P : K →ₐ[k] Ω, IsPointOverValuation (Desingularization.restrict (normValuation Ω) K) P →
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

theorem norm_apply_eq_of_isPointOverValuation {P : K →ₐ[k] Ω} (hP : IsPointOverValuation (Desingularization.restrict (normValuation Ω) K) P) (z : K) : ‖P z‖ = ‖(z : Ω)‖ := by
  have h := hP z
  rw [ExistsLetterExtension.restrict_normValuation_apply] at h
  exact congrArg (fun r : ℝ≥0 => (r : ℝ)) h

theorem isCentredPoint_algEquiv_comp_of_norm_eq (B : Subalgebra k Ω) {r : ℕ} (x : Fin r → Ω) (hB : IsCentredPoint B x B.val) (ι : Ω ≃ₐ[k] Ω)
    (hι : ∀ z, ‖ι z‖ = ‖z‖) : IsCentredPoint B x ((ι : Ω →ₐ[k] Ω).comp B.val) := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · have h := hB.1 f
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Subalgebra.coe_val, hι] at h ⊢
    exact h
  · have h := hB.2 i f hf
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Subalgebra.coe_val, hι] at h ⊢
    exact h

variable {X : ChartTowerData p K a FF ℓA}

theorem inverseLaw_of_isGaussTuple (hB : LargeField k Ω) (hK : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) K)) (hga : IsGaussTuple (normValuation Ω) K.val a 1)
    [CompleteSpace Ω] [IsAlgClosed Ω] : InverseLaw X := by
  intro P hP s hs
  set P' := X.Θ.act P s with hP'def
  have hP' : IsPointOverValuation (Desingularization.restrict (normValuation Ω) K) P' := HenselianExtensionMap.isPointOverValuation_act X.Θ hP hs
  have htrK : Algebra.trdeg k K < Cardinal.aleph0 := PushedEmbedding.finite_trdeg X
  have hM : Algebra.trdeg k P.fieldRange < Cardinal.aleph0 := by
    rw [JacobianBound.trdeg_fieldRange]; exact htrK
  have hL := PushedEmbedding.trdeg_sup_finite_of_fg P.fieldRange P'.fieldRange hM (PushedEmbedding.fieldRange_fg P' hK.1)
  obtain ⟨α, hα⟩ := hB.gauss _ hL N 1 (fun _ => one_pos)
  have hα1 : IsGaussTuple (normValuation Ω) P α 1 := isGaussTuple_of_fieldRange_le P _ le_sup_left hα
  have hα2 : IsGaussTuple (normValuation Ω) P' α 1 := isGaussTuple_of_fieldRange_le P' _ le_sup_right hα
  obtain ⟨ι₁, hι₁, hι₁K, hι₁a⟩ := TowerExtensions.GenericShiftDynamics.exists_isometry_extend_of_isGaussTuple hB htrK P (norm_apply_eq_of_isPointOverValuation hP) a α hga hα1
  obtain ⟨ι₂, hι₂, hι₂K, hι₂a⟩ := TowerExtensions.GenericShiftDynamics.exists_isometry_extend_of_isGaussTuple hB htrK P' (norm_apply_eq_of_isPointOverValuation hP') a α hga hα2
  have hid := ProductChartPushforward.UniformNearness.isCentredPoint_val_productChartRing_secondChart (X := X) hga
  obtain ⟨π, hπv, hπ⟩ : ∃ π : productChartRing X.C₂ a →ₐ[k] Ω, (∀ z, π z = ι₁ (z : Ω)) ∧ IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π :=
    ⟨_, fun _ => rfl, isCentredPoint_algEquiv_comp_of_norm_eq _ _ hid ι₁ hι₁⟩
  obtain ⟨π', hπ'v, hπ'⟩ : ∃ π : productChartRing X.C₂ a →ₐ[k] Ω, (∀ z, π z = ι₂ (z : Ω)) ∧ IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π :=
    ⟨_, fun _ => rfl, isCentredPoint_algEquiv_comp_of_norm_eq _ _ hid ι₂ hι₂⟩
  have hRa : productChartRing X.C₁ a ≤ productChartRing X.C₂ a := ProductChartPushforward.UniformNearness.productChartRing_mono (X.h₂ true).le.1.1
  have h₁ : X.C₁.R ≤ productChartRing X.C₁ a := ProductChartPushforward.UniformNearness.localRing_le_productChartRing X.C₁
  have h₂ : X.C₂.R ≤ productChartRing X.C₂ a := ProductChartPushforward.UniformNearness.localRing_le_productChartRing X.C₂
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = π.comp (Subalgebra.inclusion hRa) := ⟨_, rfl⟩
  have hQv : ∀ f, Q f = ι₁ (f : Ω) := fun f => by
    rw [hQdef, AlgHom.comp_apply, hπv, Subalgebra.coe_inclusion]
  have hπ'i : ∀ f, (π'.comp (Subalgebra.inclusion hRa)) f = ι₂ (f : Ω) := fun f => by
    rw [AlgHom.comp_apply, hπ'v, Subalgebra.coe_inclusion]
  have hQ6 : Q ∈ X.Lev 6 := hQdef ▸ X.lev_top hRa π hπ
  have hQ2 : Q ∈ X.Lev 2 := ProductChartPushforward.UniformNearness.pointLevel_antitone X (by norm_num) hQ6
  have hQ1 : Q ∈ X.Lev 1 := ProductChartPushforward.UniformNearness.pointLevel_antitone X (by norm_num) hQ6
  have hsρ : ∀ i, ‖s i‖₊ ≤ X.ρ := fun i => (by exact_mod_cast hs i : ‖s i‖₊ ≤ 1).trans X.ρ_gt.le
  have hto : restrictToChartRing X.C₂ h₂ π = restrictPoint P (chartSubring X.C₂) :=
    RingHom.ext fun b => (hπv _).trans (hι₁K (b : K))
  have hto' : restrictToChartRing X.C₂ h₂ π' = restrictPoint P' (chartSubring X.C₂) :=
    RingHom.ext fun b => (hπ'v _).trans (hι₂K (b : K))
  have e1 := (X.mΘ_eq hRa h₁ h₂ π hπ).1 true s hsρ
  rw [hto, ← hQdef] at e1
  have e1' : restrictToChartRing X.C₁ h₁ (X.mΘ true s Q) = restrictPoint P' (chartSubring X.C₁) := by
    rw [e1]; exact (X.h₂ true).act P s hP hs
  have hQ1' : X.mΘ true s Q = π'.comp (Subalgebra.inclusion hRa) := by
    refine TowerExtensions.Specialization.GenericBallPoints.BallPointLevels.productChartRing_algHom_ext X.C₁ _ _ (fun f hf => ?_) (fun i f hf => ?_) (fun f hf => ?_)
    · have h := congrArg (fun g => g ⟨⟨(f : Ω), X.C₁.mem_field_of_mem_localRing hf⟩, hf⟩) e1'
      exact h.trans ((hπ'i f).trans (hι₂K ⟨(f : Ω), X.C₁.mem_field_of_mem_localRing hf⟩)).symm
    · rw [(X.moves_apply_coordinate_eq Q hQ1 i f hf).1 true s hsρ, hQv, hπ'i, hf, hι₁a, hι₂a]
    · rw [hπ'i]
      intro h0
      have h := hι₂ (f : Ω)
      rw [h0, norm_zero, hf] at h
      exact zero_ne_one h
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
  obtain ⟨g, h, rfl⟩ := ProductChartPushforward.ThetaPushExtension.exists_eq_div_chartSubring X.C₁ f
  rw [map_div₀, map_div₀, hC1, hC1]

end Desingularization.SemistableReduction.SingularLocusIdeals.InverseLaw
