import Desingularization.SemistableReduction.CubeCharts.IdealNormBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CellDecompositionExists
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem exists_logCoordinates_taylorMap_of_isGoodAtCenter (hV : BirationalAlgebra.NormalVarietyProperties k) (hN : BirationalAlgebra.NormalizedBlowupChartDescription k) (hTP : LogCharts.ExistsUniqueTaylorMapAtPoint k) {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}
    {s : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {w : Desingularization.LogRegularModels.SeminormPoint k K} (hg : IsLogRegularAtCenterOnBlowup F s w) :
    ∃ R, IsCenterOnNormalizedBlowup F s w R ∧ IsPoint R ∧ ∃ (c : Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.pullback F.X F.π R))
      (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K),
      (∀ f, constantCoeff (τ f) = f) ∧ IsLogTranslation c 1 τ := by
  obtain ⟨R, hCn, ⟨c⟩⟩ := hg
  obtain ⟨A, hA, hRA, -⟩ := hV.pt (hN.var F.var hs.1).1 hCn.1
  have hpt : IsPoint R := ⟨A, hA, hRA⟩
  obtain ⟨τ, h0, hT, -⟩ := (hTP K (Desingularization.LogRegularModels.pullback F.X F.π) R hpt c).1 1
  exact ⟨R, hCn, hpt, c, τ, h0, hT⟩

theorem maxDerivNorm_mono_ballSup_mono (hT : TaylorMapComputesDerivNormAndBallSup k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hN : BirationalAlgebra.NormalizedBlowupChartDescription k) (hTP : LogCharts.ExistsUniqueTaylorMapAtPoint k) {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}
    {s J J' : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J) (hJ' : F.IsAdmissibleIdeal F.X J')
    (hsub : ∀ R ∈ F.X, J R ⊆ J' R) {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w ∈ F.tube F.X) (hg : IsLogRegularAtCenterOnBlowup F s w) :
    (∀ n, maxDerivNorm F s J n w ≤ maxDerivNorm F s J' n w) ∧ ∀ r, 0 ≤ r → r ≤ 1 → ballSup F s J r w ≤ ballSup F s J' r w := by
  obtain ⟨R, hCn, -, c, τ, h0, hTy⟩ := exists_logCoordinates_taylorMap_of_isGoodAtCenter hV hN hTP hs hg
  have t1 := hT K j F s J hs hJ w hw R hCn c τ h0 hTy
  have t2 := hT K j F s J' hs hJ' w hw R hCn c τ h0 hTy
  refine ⟨fun n => ?_, fun r h0 h1 => ?_⟩
  · obtain ⟨f, hf, d, hd, he⟩ := (t1.1 n).2
    rw [← he]
    exact (t2.1 n).1 f (pullback_mono hsub R hf) d hd
  · obtain ⟨f, hf, d, he⟩ := (t1.2 r h0 h1).2
    rw [← he]
    exact (t2.2 r h0 h1).1 f (pullback_mono hsub R hf) d

end

theorem exists_uniform_lt_one_of_isCompact {X : Type*} [TopologicalSpace X] {Q : Set X} (hQ : IsCompact Q) (P : X → ℝ → Prop)
    (hmono : ∀ x ∈ Q, ∀ ρ ρ', P x ρ → ρ ≤ ρ' → ρ' < 1 → P x ρ')
    (hloc : ∀ x0 ∈ Q, ∃ ρ, ρ < 1 ∧ ∃ U ∈ nhds x0, ∀ x ∈ U ∩ Q, P x ρ) :
    ∃ m, 0 < m ∧ m < 1 ∧ ∀ x ∈ Q, P x m := by
  choose ρ hρ U hU hP using hloc
  obtain ⟨t, ht⟩ := hQ.elim_nhds_subcover' U hU
  classical
  let m : ℝ := t.fold max (1/2) fun x => ρ x.1 x.2
  have hm1 : m < 1 := by
    show t.fold max (1/2) (fun x => ρ x.1 x.2) < 1
    rw [Finset.fold_max_lt]
    exact ⟨by norm_num, fun x _ => hρ x.1 x.2⟩
  have hm0 : 0 < m := by
    have h2 : (1/2 : ℝ) ≤ m := by
      show (1/2 : ℝ) ≤ t.fold max (1/2) (fun x => ρ x.1 x.2)
      rw [Finset.le_fold_max]
      exact Or.inl le_rfl
    linarith
  refine ⟨m, hm0, hm1, fun x hx => ?_⟩
  have hcov := ht hx
  simp only [Set.mem_iUnion] at hcov
  obtain ⟨y, hy, hxy⟩ := hcov
  have hle : ρ y.1 y.2 ≤ m := by
    show ρ y.1 y.2 ≤ t.fold max (1/2) (fun x => ρ x.1 x.2)
    rw [Finset.le_fold_max]
    exact Or.inr ⟨y, hy, le_rfl⟩
  exact hmono x hx _ _ (hP y.1 y.2 x ⟨hxy, hx⟩) hle hm1

end Desingularization.SemistableReduction.CubeTranslations.CellDecompositionExists
