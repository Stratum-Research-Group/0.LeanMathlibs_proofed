import Desingularization.SemistableReduction.CubeCharts.UniformIdealNormBounds
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.IdealNormBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CellDecompositionExists
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecompositionExists.exists_stableIdeal_eq_coeffSpan (hStab : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) :
    ∃ Jst, A.IsStable Jst ∧ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable A.c A.space Jst ∧
      ∀ R ∈ A.space, J R ⊆ Jst R ∧ ∀ l, A.c.IsPresentationWordAt R l → Jst R = coeffSpan R (composeList l).τ (J R) := by
  obtain ⟨Jst, hS, hsub, -⟩ := hStab.stab A.c A.F.var A.F.inv hJ.1
  have hinv := ((hStab.sinv A.c A.F.var A.F.inv).1 hS).1
  refine ⟨Jst, ⟨⟨hinv.1, hinv.2.1, ?_⟩, hinv.2.2⟩, hS, hsub⟩
  intro R hR f hf
  obtain ⟨hfR, n, hn⟩ := hJ.2.2 R hR hf
  refine ⟨hfR, n, ?_⟩
  have hn' : f ^ n ∈ Submodule.span R (J R) := hn
  exact Submodule.span_mono (hsub R hR).1 hn'

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecompositionExists.exists_nhds_idealNorm_lt_ballSup (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hN : BirationalAlgebra.NormalizedBlowupChartDescription k) (hTP : LogCharts.ExistsUniqueTaylorMapAtPoint k) (hPt : SeminormPointProperties k)
    (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hWeightedBoundProperties : WeightedBoundProperties k) (hCh : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hSA : CoeffSpanProperties k) (hStab : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) (hDE : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsStableIdealNormEq k)
    {ι : Type} {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {Ξ : Desingularization.LogRegularModels.IdealSheaf k A.K} (hΞ : A.IsStable Ξ) {S Q : Set (ι → ℝ)} (hQS : Q ⊆ S)
    (ζ : (ι → ℝ) → A.Point) (hcont : ∀ J, Desingularization.LogRegularModels.IsCoherentIdeal A.space J → ContinuousOn (fun c => A.idealNorm J (ζ c)) S)
    (hgd : ∀ r ∈ Q, IsLogRegularAtCenterOnBlowup A.F Ξ (ζ r)) (hG : ∀ r ∈ Q, _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsGaussPoint A (ζ r))
    (hns : ∀ r ∈ Q, ¬ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall A Ξ (ζ r)) :
    ∀ r0 ∈ Q, ∃ ρ, ρ < 1 ∧ ∃ U ∈ nhds r0, ∀ r ∈ U ∩ Q,
      0 ≤ ρ ∧ ∃ J, A.F.IsAdmissibleIdeal A.space J ∧ A.idealNorm J (ζ r) < ballSup A.F Ξ J ρ (ζ r) := by
  intro r0 hr0
  have tb0 := (hG r0 hr0).1
  have hΞq : A.F.IsAdmissibleIdeal A.space Ξ := hΞ.1
  have hnot := hns r0 hr0
  unfold _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall at hnot
  have hex : ∃ J, A.F.IsAdmissibleIdeal A.space J ∧ ¬ A.ModelBoundsTaylorNorm Ξ J (ζ r0) := by
    by_contra hc; push Not at hc; exact hnot ⟨hgd r0 hr0, hc⟩
  obtain ⟨J, hJ, hnJ⟩ := hex
  have num0 := hC.num A.K A.j A.F Ξ J hΞq hJ (ζ r0) tb0
  have hlt1 : A.idealNorm J (ζ r0) < ballSup A.F Ξ J 1 (ζ r0) := by
    by_contra hc; push Not at hc; exact hnJ (num0.1.2 ⟨hgd r0 hr0, hc⟩)
  obtain ⟨-, -, -, -, -, -, hrad, -, hsup, -⟩ := num0.2 (hgd r0 hr0)
  have hρ : ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ A.idealNorm J (ζ r0) < ballSup A.F Ξ J ρ (ζ r0) := by
    by_contra hc; push Not at hc
    exact absurd (hsup _ fun r h0 h1 => hc r h0 h1) (not_le.2 hlt1)
  obtain ⟨ρ, hρ0, hρ1, hρlt⟩ := hρ
  obtain ⟨n, hn⟩ := (hrad ρ hρ0 hρ1.le).2
  obtain ⟨Jst, hSt, hSI, hsub⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecompositionExists.exists_stableIdeal_eq_coeffSpan hStab A hJ
  have hJstq : A.F.IsAdmissibleIdeal A.space Jst := hSt.1
  obtain ⟨D, d, hD, hDeq⟩ := hDE A Ξ Jst n hΞ hSt hSI
  obtain ⟨R, hR, hcen, -, -, l, hl, hkeep, hbd⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecompositionExists.exists_isBoundedOnPolydisc_of_isGaussPoint hWeightedBoundProperties hCh hSA A.c A.F.var A.F.inv (hG r0 hr0).2
  have hnm : A.idealNorm Jst (ζ r0) ≤ A.idealNorm J (ζ r0) :=
    idealNorm_le_of_eq_coeffSpan hWeightedBoundProperties hPt hV hB A.F.var hJ.1 hJstq.1 hR hcen _ hkeep hbd ((hsub R hR).2 l hl)
  have hdn : maxDerivNorm A.F Ξ J n (ζ r0) ≤ maxDerivNorm A.F Ξ Jst n (ζ r0) :=
    (maxDerivNorm_mono_ballSup_mono hC.taylorExpansion hV hN hTP hΞq hJ hJstq (fun R hR => (hsub R hR).1) tb0 (hgd r0 hr0)).1 n
  have hposΞ : ∀ r ∈ Q, 0 < A.idealNorm Ξ (ζ r) := fun r hr =>
    ((hC.num A.K A.j A.F Ξ Ξ hΞq hΞq (ζ r) (hG r hr).1).2 (hgd r hr)).2.1
  let g : (ι → ℝ) → ℝ := fun r => A.idealNorm D (ζ r) / A.idealNorm Ξ (ζ r) ^ d * ρ ^ n - A.idealNorm Jst (ζ r)
  have hgc : ContinuousOn g Q := by
    have c1 := (hcont D hD.1.1).mono hQS
    have c2 := (hcont Ξ hΞq.1).mono hQS
    have c3 := (hcont Jst hJstq.1).mono hQS
    exact ((c1.div (c2.pow d) (fun r hr => pow_ne_zero _ (hposΞ r hr).ne')).mul continuousOn_const).sub c3
  have hdn_eq : ∀ r ∈ Q, maxDerivNorm A.F Ξ Jst n (ζ r) = A.idealNorm D (ζ r) / A.idealNorm Ξ (ζ r) ^ d := by
    intro r hr
    have e := hDeq (ζ r) (hG r hr).1 (hgd r hr)
    rw [e, mul_div_cancel_left₀ _ (pow_ne_zero _ (hposΞ r hr).ne')]
  have hg0 : 0 < g r0 := by
    show 0 < A.idealNorm D (ζ r0) / A.idealNorm Ξ (ζ r0) ^ d * ρ ^ n - A.idealNorm Jst (ζ r0)
    rw [← hdn_eq r0 hr0]
    have : maxDerivNorm A.F Ξ J n (ζ r0) * ρ ^ n ≤ maxDerivNorm A.F Ξ Jst n (ζ r0) * ρ ^ n :=
      mul_le_mul_of_nonneg_right hdn (pow_nonneg hρ0 n)
    linarith
  have hev : ∀ᶠ r in nhdsWithin r0 Q, 0 < g r := (hgc r0 hr0).eventually (lt_mem_nhds hg0)
  obtain ⟨U, hU, hUQ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
  refine ⟨ρ, hρ1, U, hU, fun r hr => ⟨hρ0, Jst, hJstq, ?_⟩⟩
  have hgr : 0 < g r := hUQ hr
  have hrQ := hr.2
  have num := hC.num A.K A.j A.F Ξ Jst hΞq hJstq (ζ r) (hG r hrQ).1
  have h1 := ((num.2 (hgd r hrQ)).2.2.2.2.2.2.1 ρ hρ0 hρ1.le).1 n
  rw [hdn_eq r hrQ] at h1
  have : 0 < A.idealNorm D (ζ r) / A.idealNorm Ξ (ζ r) ^ d * ρ ^ n - A.idealNorm Jst (ζ r) := hgr
  linarith

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecompositionExists.exists_uniform_idealNorm_lt_ballSup (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hN : BirationalAlgebra.NormalizedBlowupChartDescription k) (hTP : LogCharts.ExistsUniqueTaylorMapAtPoint k) (hPt : SeminormPointProperties k)
    (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hWeightedBoundProperties : WeightedBoundProperties k) (hCh : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hSA : CoeffSpanProperties k) (hStab : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) (hDE : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsStableIdealNormEq k)
    {ι : Type} {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {Ξ : Desingularization.LogRegularModels.IdealSheaf k A.K} (hΞ : A.IsStable Ξ) {S Q : Set (ι → ℝ)} (hQ : IsCompact Q) (hQS : Q ⊆ S)
    (ζ : (ι → ℝ) → A.Point) (hcont : ∀ J, Desingularization.LogRegularModels.IsCoherentIdeal A.space J → ContinuousOn (fun c => A.idealNorm J (ζ c)) S)
    (hgd : ∀ r ∈ Q, IsLogRegularAtCenterOnBlowup A.F Ξ (ζ r)) (hG : ∀ r ∈ Q, _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsGaussPoint A (ζ r))
    (hns : ∀ r ∈ Q, ¬ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall A Ξ (ζ r)) :
    ∃ m, 0 < m ∧ m < 1 ∧ ∀ r ∈ Q, ∃ J, A.F.IsAdmissibleIdeal A.space J ∧ A.idealNorm J (ζ r) < ballSup A.F Ξ J m (ζ r) := by
  have hloc := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecompositionExists.exists_nhds_idealNorm_lt_ballSup hC hV hN hTP hPt hB hWeightedBoundProperties hCh hSA hStab hDE hΞ hQS ζ hcont hgd hG hns
  have hmono : ∀ r ∈ Q, ∀ ρ ρ', (0 ≤ ρ ∧ ∃ J, A.F.IsAdmissibleIdeal A.space J ∧ A.idealNorm J (ζ r) < ballSup A.F Ξ J ρ (ζ r)) → ρ ≤ ρ' →
      ρ' < 1 → (0 ≤ ρ' ∧ ∃ J, A.F.IsAdmissibleIdeal A.space J ∧ A.idealNorm J (ζ r) < ballSup A.F Ξ J ρ' (ζ r)) := by
    rintro r hr ρ ρ' ⟨h0, J, hJ, hlt⟩ hle hlt1
    refine ⟨h0.trans hle, J, hJ, lt_of_lt_of_le hlt ?_⟩
    have num := hC.num A.K A.j A.F Ξ J hΞ.1 hJ (ζ r) (hG r hr).1
    exact (num.2 (hgd r hr)).2.2.2.2.2.2.2.1 ρ ρ' h0 hle hlt1.le
  obtain ⟨m, hm0, hm1, hP⟩ := exists_uniform_lt_one_of_isCompact hQ
    (fun r ρ => 0 ≤ ρ ∧ ∃ J, A.F.IsAdmissibleIdeal A.space J ∧ A.idealNorm J (ζ r) < ballSup A.F Ξ J ρ (ζ r)) hmono hloc
  exact ⟨m, hm0, hm1, fun r hr => (hP r hr).2⟩

end Desingularization.SemistableReduction.CubeTranslations.CellDecompositionExists
