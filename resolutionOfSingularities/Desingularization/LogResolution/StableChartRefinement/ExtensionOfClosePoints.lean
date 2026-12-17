import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.LetterMoveRestriction
import Desingularization.LogResolution.StableChartRefinement.NearnessInHenselization
import Desingularization.LogResolution.StableChartRefinement.DenseValueGroup
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartPointTower Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
  {k : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem extendsOfClose (hB : IsLargeHahnField k Ω) (hE : HasLocalMonomialization κg (normValuation Ω) K) (hga : IsGaussTuple (normValuation Ω) K.val a 1) : ExtendsOfClose X := by
  intro P hP W hW
  rw [X.close_def] at hW
  obtain ⟨hW1, hW2, hW3⟩ := hW
  have hw : Henselization.IsTrivialOn k Ω (normValuation Ω) := DenseValueGroup.isTrivialOn_of_isLargeHahnField hB
  have hK : X.C₁.R ≤ K.toSubalgebra := fun f hf => mem_of_mem_centerRing X.C₁ hf
  set PK : K →ₐ[k] Ω := P.comp (baseInclusion K a) with hPKdef
  set WR : X.C₁.R →ₐ[k] Ω := W.comp (Subalgebra.inclusion (centerRing_firstChart_le_centerSubalgebraAdjoin X)) with hWRdef
  have hPKn : ∀ f : K, ‖PK f‖ = ‖(f : Ω)‖ := fun f => hP _
  have hPK : ∀ f : K, normValuation Ω (PK f) = normValuation Ω f := fun f => by
    rw [ChartDynamics.GaussStableDynamics.normValuation_apply, ChartDynamics.GaussStableDynamics.normValuation_apply]; ext; exact hPKn f
  have hNear : Desingularization.LogResolution.LocalUniformizationCharts.IsNear (normValuation Ω) X.C₁ (PK.comp (Subalgebra.inclusion hK)) WR X.θ := by
    obtain ⟨θu, hθu, hW1⟩ := hW1
    refine ⟨⟨θu.toNNReal, Real.toNNReal_lt_one.2 hθu, fun f => ?_⟩, fun i f m hf hm => ?_⟩
    · have := hW1 ⟨f, centerRing_firstChart_le_centerSubalgebraAdjoin X f.2⟩
      rw [ChartDynamics.GaussStableDynamics.normValuation_apply]; exact NNReal.coe_le_coe.1 (this.trans (Real.le_coe_toNNReal θu))
    · have h2 := hW2 i ⟨f, centerRing_firstChart_le_centerSubalgebraAdjoin X f.2⟩ hf
      rw [ChartDynamics.GaussStableDynamics.normValuation_apply, ChartDynamics.GaussStableDynamics.normValuation_apply]
      have hm' : ‖(PK.comp (Subalgebra.inclusion hK)) m‖₊ = ‖X.C₁.logNormalizer i‖₊ := by
        have := hPKn ⟨m, hK m.2⟩
        rw [← hm]
        show ‖PK ⟨m, hK m.2⟩‖₊ = ‖(m : Ω)‖₊
        exact NNReal.eq this
      rw [hm']; exact h2
  have he := (Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.expNegEpsProperties_of_isTrivialOn hw) κg K hE X.C₁ X.G₁
  have he1 : X.C₁.infLogJacobianNorm ≤ 1 := he.1
  have hθ := X.θ_lt
  have hδ : X.θ < X.C₁.infLogJacobianNorm ^ 2 :=
    lt_of_lt_of_le hθ (pow_le_pow_of_le_one zero_le he1 (by norm_num))
  obtain ⟨Q', hQ'1, hQ'2⟩ := Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.existsExtensionOfNearPoint_of_isTrivialOn hw κg K hE X.C₁ X.G₁ hK Ω (normValuation Ω) NormValuationCompleteness.isCompleteValuation_normValuation PK WR X.θ hPK hNear hδ
  have hε0 : 0 < X.C₁.infLogJacobianNorm := by
    by_contra h0
    have : X.C₁.infLogJacobianNorm = 0 := le_antisymm (not_lt.1 h0) zero_le
    rw [this] at hθ; simp at hθ
  have hθε : X.θ < X.C₁.infLogJacobianNorm :=
    lt_of_lt_of_le hθ (pow_le_of_le_one zero_le he1 (by norm_num))
  set ε : ℝ := (X.C₁.infLogJacobianNorm : ℝ) with hεdef
  have hε0' : (0 : ℝ) < ε := by exact_mod_cast hε0
  have hθ' : (X.θ : ℝ) / ε < 1 := by
    rw [div_lt_one hε0']; exact_mod_cast hθε
  have hnear : ∀ f : K, ‖Q' f - PK f‖ ≤ (X.θ / ε) * ‖PK f‖ := fun f => by
    have h := hQ'2 f
    rw [ChartDynamics.GaussStableDynamics.normValuation_apply, ChartDynamics.GaussStableDynamics.normValuation_apply] at h
    have h' : ‖Q' f - PK f‖ * ε ≤ X.θ * ‖PK f‖ := by exact_mod_cast h
    rw [div_mul_eq_mul_div, le_div_iff₀ hε0']; exact h'
  have hsg : Desingularization.AbsorbingWords.SameGraded PK Q' := fun f hf => by
    have hpos : 0 < ‖PK f‖ := by rw [hPKn]; exact norm_pos_iff.2 (by simpa using hf)
    exact lt_of_le_of_lt (hnear f) (mul_lt_of_lt_one_left hpos hθ')
  have hQ'n : ∀ f : K, ‖Q' f‖ = ‖(f : Ω)‖ := fun f => by rw [hsg.norm_eq, hPKn]
  have hGP := isGaussTuple_comp_of_isometry (le_sup_left : K ≤ adjoinTuple K a) (Desingularization.LogResolution.AdditiveWords.GaussExtension.mem_adjoinTuple K a) hga P hP
  have hGQ := isGaussTuple_of_sameGraded hsg hGP
  obtain ⟨P₁, h1, h2, h3⟩ := exists_isometric_extension_of_isGaussTuple (le_sup_left : K ≤ adjoinTuple K a) (Desingularization.LogResolution.AdditiveWords.GaussExtension.mem_adjoinTuple K a) le_rfl
    (fun _ => one_pos) hga hQ'n hGQ
  have hP₁K : IsNear (P.comp (baseInclusion K a)) (P₁.comp (baseInclusion K a)) :=
    ⟨X.θ / ε, hθ', fun f => by
      show ‖P₁ (baseInclusion K a f) - PK f‖ ≤ _
      rw [show P₁ (baseInclusion K a f) = Q' f from h1 f]; exact hnear f⟩
  obtain ⟨θ'', hθ'', hfin⟩ := exists_lt_one_norm_sub_le_of_nearK hga (χ₁ := P) (χ₂ := P₁) hP (fun i => (h2 i).symm) hP₁K
  refine ⟨P₁, fun f => ?_, fun x hx => ?_⟩
  · have e := algHom_ext_firstChart X (P₁.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_adjoinTuple X))) W (fun g hg => ?_) (fun i => ?_)
    · exact congrArg (fun φ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω => φ f) e
    · show P₁ ⟨g, _⟩ = W ⟨g, centerRing_firstChart_le_centerSubalgebraAdjoin X hg⟩
      have := h1 ⟨g, mem_of_mem_centerRing X.C₁ hg⟩
      have e2 := hQ'1 ⟨g, hg⟩
      exact this.trans e2
    · show P₁ ⟨a i, _⟩ = W ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩
      rw [hW3 i ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ rfl]
      exact h2 i
  · have hpos : 0 < ‖(x : Ω)‖ := norm_pos_iff.2 (by simpa using hx)
    rw [hP]
    exact lt_of_le_of_lt (hfin x) (mul_lt_of_lt_one_left hpos hθ'')

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
