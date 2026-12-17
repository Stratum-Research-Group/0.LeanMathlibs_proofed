import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.LetterMoveRestriction
import Desingularization.SemistableReduction.StableCharts.NearAutomorphisms
import Desingularization.SemistableReduction.StableCharts.DenseValueGroup
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics Desingularization.SemistableReduction.FormalFlows.TowerOverChart Desingularization.SemistableReduction.FormalFlows.TowerOverChart.WordEvaluation Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
  {k : Type u} [Field k] [Desingularization.PerfectBaseField k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem closeExtensionProperty_of_hasLocalMonomialization (hB : LargeField k Ω) (hE : HasLocalMonomialization (normValuation Ω) K) (hga : IsGaussTuple (normValuation Ω) K.val a 1) : CloseExtensionProperty X := by
  intro P hP W hW
  rw [X.close_def] at hW
  obtain ⟨hW1, hW2, hW3⟩ := hW
  have hw : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω) := NormValuation.isTrivialOnBase_of_largeField hB
  have hK : X.C₁.R ≤ K.toSubalgebra := fun f hf => mem_of_mem_localRing X.C₁ hf
  set PK : K →ₐ[k] Ω := P.comp (inclusionAdjoin K a) with hPKdef
  set WR : X.C₁.R →ₐ[k] Ω := W.comp (Subalgebra.inclusion (firstChart_le_productChartRing X)) with hWRdef
  have hPKn : ∀ f : K, ‖PK f‖ = ‖(f : Ω)‖ := fun f => hP _
  have hPK : ∀ f : K, normValuation Ω (PK f) = normValuation Ω f := fun f => by
    rw [TowerExtensions.GenericShiftDynamics.normValuation_apply, TowerExtensions.GenericShiftDynamics.normValuation_apply]; ext; exact hPKn f
  have hNear : Desingularization.SemistableReduction.Charts.IsNear (normValuation Ω) X.C₁ (PK.comp (Subalgebra.inclusion hK)) WR X.θ := by
    refine ⟨fun f => ?_, fun i f m hf hm => ?_⟩
    · have := hW1 ⟨f, firstChart_le_productChartRing X f.2⟩
      rw [TowerExtensions.GenericShiftDynamics.normValuation_apply]; exact_mod_cast this
    · have h2 := hW2 i ⟨f, firstChart_le_productChartRing X f.2⟩ hf
      rw [TowerExtensions.GenericShiftDynamics.normValuation_apply, TowerExtensions.GenericShiftDynamics.normValuation_apply]
      have hm' : ‖(PK.comp (Subalgebra.inclusion hK)) m‖₊ = ‖X.C₁.logNormalizer i‖₊ := by
        have := hPKn ⟨m, hK m.2⟩
        rw [← hm]
        show ‖PK ⟨m, hK m.2⟩‖₊ = ‖(m : Ω)‖₊
        exact NNReal.eq this
      rw [hm']; exact h2
  have he := (Desingularization.SemistableReduction.Charts.TrivialOnBase.expNegEpsMonotoneTendstoOne_of_isTrivialOnBase hw) K hE X.C₁
  have he1 : X.C₁.infLogJacobianValuation ≤ 1 := he.1
  have hθ := X.θ_lt
  have hδ : X.θ < X.C₁.infLogJacobianValuation ^ 2 :=
    lt_of_lt_of_le hθ (pow_le_pow_of_le_one zero_le he1 (by norm_num))
  obtain ⟨Q', hQ'1, hQ'2⟩ := Desingularization.SemistableReduction.Charts.TrivialOnBase.existsLiftOfNearPoint_of_isTrivialOnBase hw K hE X.C₁ hK Ω (normValuation Ω) PK WR X.θ hPK hNear hδ
  have hε0 : 0 < X.C₁.infLogJacobianValuation := by
    by_contra h0
    have : X.C₁.infLogJacobianValuation = 0 := le_antisymm (not_lt.1 h0) zero_le
    rw [this] at hθ; simp at hθ
  have hθε : X.θ < X.C₁.infLogJacobianValuation :=
    lt_of_lt_of_le hθ (pow_le_of_le_one zero_le he1 (by norm_num))
  set ε : ℝ := (X.C₁.infLogJacobianValuation : ℝ) with hεdef
  have hε0' : (0 : ℝ) < ε := by exact_mod_cast hε0
  have hθ' : (X.θ : ℝ) / ε < 1 := by
    rw [div_lt_one hε0']; exact_mod_cast hθε
  have hnear : ∀ f : K, ‖Q' f - PK f‖ ≤ (X.θ / ε) * ‖PK f‖ := fun f => by
    have h := hQ'2 f
    rw [TowerExtensions.GenericShiftDynamics.normValuation_apply, TowerExtensions.GenericShiftDynamics.normValuation_apply] at h
    have h' : ‖Q' f - PK f‖ * ε ≤ X.θ * ‖PK f‖ := by exact_mod_cast h
    rw [div_mul_eq_mul_div, le_div_iff₀ hε0']; exact h'
  have hsg : Desingularization.AbsorbingWords.SameGraded PK Q' := fun f hf => by
    have hpos : 0 < ‖PK f‖ := by rw [hPKn]; exact norm_pos_iff.2 (by simpa using hf)
    exact lt_of_le_of_lt (hnear f) (mul_lt_of_lt_one_left hpos hθ')
  have hQ'n : ∀ f : K, ‖Q' f‖ = ‖(f : Ω)‖ := fun f => by rw [hsg.norm_eq, hPKn]
  have hGP := isGaussTuple_comp_isometry (le_sup_left : K ≤ adjoinTuple K a) (Desingularization.SemistableReduction.EquivariantActions.ActionExtension.apply_mem_adjoinTuple K a) hga P hP
  have hGQ := isGaussTuple_of_sameGraded hsg hGP
  obtain ⟨P₁, h1, h2, h3⟩ := exists_isometric_extension_of_isGaussTuple (le_sup_left : K ≤ adjoinTuple K a) (Desingularization.SemistableReduction.EquivariantActions.ActionExtension.apply_mem_adjoinTuple K a) le_rfl
    (fun _ => one_pos) hga hQ'n hGQ
  have hP₁K : IsNear (P.comp (inclusionAdjoin K a)) (P₁.comp (inclusionAdjoin K a)) :=
    ⟨X.θ / ε, hθ', fun f => by
      show ‖P₁ (inclusionAdjoin K a f) - PK f‖ ≤ _
      rw [show P₁ (inclusionAdjoin K a f) = Q' f from h1 f]; exact hnear f⟩
  obtain ⟨θ'', hθ'', hfin⟩ := exists_norm_sub_le_of_isNear hga (χ₁ := P) (χ₂ := P₁) hP (fun i => (h2 i).symm) hP₁K
  refine ⟨P₁, fun f => ?_, fun x hx => ?_⟩
  · have e := productChartRing_algHom_ext X (P₁.comp (Subalgebra.inclusion (productChartRing_firstChart_le_adjoinTuple X))) W (fun g hg => ?_) (fun i => ?_)
    · exact congrArg (fun φ : productChartRing X.C₁ a →ₐ[k] Ω => φ f) e
    · show P₁ ⟨g, _⟩ = W ⟨g, firstChart_le_productChartRing X hg⟩
      have := h1 ⟨g, mem_of_mem_localRing X.C₁ hg⟩
      have e2 := hQ'1 ⟨g, hg⟩
      exact this.trans e2
    · show P₁ ⟨a i, _⟩ = W ⟨a i, tuple_mem_productChartRing X.C₁ i⟩
      rw [hW3 i ⟨a i, tuple_mem_productChartRing X.C₁ i⟩ rfl]
      exact h2 i
  · have hpos : 0 < ‖(x : Ω)‖ := norm_pos_iff.2 (by simpa using hx)
    rw [hP]
    exact lt_of_le_of_lt (hfin x) (mul_lt_of_lt_one_left hpos hθ'')

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions
