import Desingularization.SemistableReduction.PolydiscInvariance.FiniteModelCenters
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.RadiusBox
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {ι : Type} [Fintype ι] {i : K →ₐ[k] K'} {v : ι → K'} {η : Desingularization.LogRegularModels.SeminormPoint k K} {ζ : (ι → ℝ) → Desingularization.LogRegularModels.SeminormPoint k K'}
  {S : Set (ι → ℝ)}

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.exists_eq_mul_prod_zpow_of_isHomogeneous (hCubeGradingDetermined : BallFamilies.CubeGradingDetermined k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K}
    {N : ι → ℕ} (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {t : B.K} (ht : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous B.F.G t) :
    ∃ (g : A.K) (e : ι → ℤ), t = i g * ∏ a, v a ^ e a := by
  obtain ⟨σ, hwt⟩ := hcube.wt
  have hq := (hCubeGradingDetermined i ι v N A.F.G B.F.G σ ⟨hcube.pos, hcube.indep, hcube.gen⟩ hwt).1
  obtain ⟨l', hl'⟩ := ht
  let l : Fin A.j → ℤ := fun j => l' (σ.symm (Sum.inl j))
  let e : ι → ℤ := fun a => l' (σ.symm (Sum.inr a))
  have hle : (fun b => Sum.elim l e (σ b)) = l' := by
    funext b
    rcases h : σ b with j | a
    · show l' (σ.symm (Sum.inl j)) = l' b; rw [← h, Equiv.symm_apply_apply]
    · show l' (σ.symm (Sum.inr a)) = l' b; rw [← h, Equiv.symm_apply_apply]
  have h2 : t ∈ (B.F.G.pc (fun b => Sum.elim l e (σ b)) : Set B.K) := by rw [hle]; exact hl'
  rw [hq l e] at h2
  obtain ⟨f, -, rfl⟩ := h2
  exact ⟨f, e, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.finite_setOf_isModelCenter_radiusBox (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hCubeGradingDetermined : BallFamilies.CubeGradingDetermined k) (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι]
    (v : ι → B.K) (N : ι → ℕ) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) (η : A.Point) (hη : η ∈ A.F.tube A.space) (ζ : (ι → ℝ) → B.Point)
    (hG : ∀ c ∈ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.radiusBox η N, IsGaussExtension i v c η (ζ c)) (s : Desingularization.LogRegularModels.IdealSheaf k B.K) (hs : B.F.IsAdmissibleIdeal B.space s) :
    {R | ∃ c ∈ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.radiusBox η N, IsCenterOnNormalizedBlowup B.F s (ζ c) R}.Finite := by
  have hnv := hL.normalizedBlowupChartDescription.var B.F.var hs.1
  obtain ⟨s', hs'f, hs'ch, hWeq⟩ := hL.var.inv_cover hnv.1 (hnv.2.2.2 B.F.G B.F.inv hs.2.1)
  have hfin : ∀ A' ∈ s', {R | R ∈ Desingularization.LogRegularModels.spec A' ∧ ∃ c ∈ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.radiusBox η N, (ζ c).HasCenter R}.Finite := by
    intro A' hA'
    obtain ⟨T, hTf, hThom, hAT⟩ := hL.grad.gens (hs'ch A' hA').2 (hs'ch A' hA').1.1
    exact finite_setOf_mem_spec_hasCenter hL.base (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.pos_of_mem_radiusBox hL hη N) hG hTf hAT fun t ht => _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.exists_eq_mul_prod_zpow_of_isHomogeneous hCubeGradingDetermined hcube (hThom t ht)
  refine (hs'f.biUnion hfin).subset ?_
  rintro R ⟨c, hc, hRW, hcen⟩
  rw [hWeq] at hRW
  obtain ⟨A', hA', hRA⟩ := Set.mem_iUnion₂.1 hRW
  exact Set.mem_iUnion₂.2 ⟨A', hA', hRA, c, hc, hcen⟩

end Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
