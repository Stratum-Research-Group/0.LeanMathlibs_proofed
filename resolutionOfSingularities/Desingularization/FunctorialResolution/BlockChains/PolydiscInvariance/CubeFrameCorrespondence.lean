import Desingularization.SemistableReduction.PolydiscInvariance.CubeFrameCorrespondence
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.FiniteModelCenters
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.GoodIdealTransport
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k K K₁ K₂ : Type u} [Field k] [Field K] [Algebra k K] [Field K₁] [Algebra k K₁] [Field K₂] [Algebra k K₂]
variable (κ : K₁ ≃ₐ[k] K₂) {ι ι' : Type} (e : ι ≃ ι') {i : K →ₐ[k] K₁} {i' : K →ₐ[k] K₂} {v : ι → K₁} {v' : ι' → K₂}

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.exists_mem_component_eq_mul_prod_zpow (hCubeGradingDetermined : BallFamilies.CubeGradingDetermined k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K}
    {N : ι → ℕ} (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {t : B.K} (ht : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous B.F.G t) :
    ∃ l, ∃ g ∈ A.F.G.pc l, ∃ n : ι → ℤ, t = i g * ∏ a, v a ^ n a := by
  obtain ⟨σ, hwt⟩ := hcube.wt
  have hq := (hCubeGradingDetermined i ι v N A.F.G B.F.G σ ⟨hcube.pos, hcube.indep, hcube.gen⟩ hwt).1
  obtain ⟨l', hl'⟩ := ht
  let l : Fin A.j → ℤ := fun j => l' (σ.symm (Sum.inl j))
  let n : ι → ℤ := fun a => l' (σ.symm (Sum.inr a))
  have hle : (fun b => Sum.elim l n (σ b)) = l' := by
    funext b
    rcases h : σ b with j | a
    · show l' (σ.symm (Sum.inl j)) = l' b; rw [← h, Equiv.symm_apply_apply]
    · show l' (σ.symm (Sum.inr a)) = l' b; rw [← h, Equiv.symm_apply_apply]
  have h2 : t ∈ (B.F.G.pc (fun b => Sum.elim l n (σ b)) : Set B.K) := by rw [hle]; exact hl'
  rw [hq l n] at h2
  obtain ⟨f, hf, rfl⟩ := h2
  exact ⟨l, f, hf, n, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.isHomogeneous_apply_of_isCube (hCubeGradingDetermined : BallFamilies.CubeGradingDetermined k) {A B B' : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {i' : A.K →ₐ[k] B'.K}
    {ι ι' : Type} [Fintype ι] [Fintype ι'] {v : ι → B.K} {v' : ι' → B'.K} {N : ι → ℕ} {N' : ι' → ℕ}
    (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) (hcube' : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B' i' v' N') (κ : B.K ≃ₐ[k] B'.K) (e : ι ≃ ι')
    (hi : ∀ f, κ (i f) = i' f) (hv : ∀ a, κ (v a) = v' (e a)) {x : B.K} (hx : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous B.F.G x) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous B'.F.G (κ x) := by
  obtain ⟨l, g, hg, n, rfl⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.exists_mem_component_eq_mul_prod_zpow hCubeGradingDetermined hcube hx
  obtain ⟨σ', hwt'⟩ := hcube'.wt
  have h := hwt' l (fun a' => n (e.symm a')) g hg
  have eq : κ (i g * ∏ a, v a ^ n a) = i' g * ∏ a', v' a' ^ n (e.symm a') := by
    rw [map_mul, hi, map_prod]
    congr 1
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_zpow₀, hv]; simp
  unfold BirationalAlgebra.IsHomogeneous; exact ⟨_, by rw [eq]; exact h⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.framesCorrespond_of_isCube (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hCubeGradingDetermined : BallFamilies.CubeGradingDetermined k) {A B B' : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {i' : A.K →ₐ[k] B'.K}
    {ι ι' : Type} [Fintype ι] [Fintype ι'] {v : ι → B.K} {v' : ι' → B'.K} {N : ι → ℕ}
    (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) (κ : B.K ≃ₐ[k] B'.K) (e : ι ≃ ι')
    (hcube' : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B' i' v' (fun a => N (e.symm a)))
    (hi : ∀ f, κ (i f) = i' f) (hv : ∀ a, κ (v a) = v' (e a)) : FramesCorrespond B.F B'.F κ := by
  have hX : B'.F.X = mapSpace κ B.F.X := by
    ext R'
    rw [hcube'.X_eq, hcube.X_eq]
    change R' ∈ cubeExtensionSpace i' A.F.X A.F.π v' (fun a => N (e.symm a)) ↔
      mapSubalgebra κ.symm R' ∈ cubeExtensionSpace i A.F.X A.F.π v N
    rw [← mapSubalgebra_mem_cubeExtensionSpace_iff κ e hL.base hi hv, mapSubalgebra_mapSubalgebra_symm]
  refine ⟨hX, fun R hR => ?_, fun x => ⟨fun h => _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.isHomogeneous_apply_of_isCube hCubeGradingDetermined hcube hcube' κ e hi hv h, fun h => ?_⟩⟩
  · have hR' : mapSubalgebra κ R ∈ B'.F.X := by rw [hX]; exact (mapSubalgebra_mem_mapSpace_iff κ).2 hR
    rw [hcube'.π_eq _ hR', hcube.π_eq _ hR, pullAlong_mapSubalgebra κ hi]
  · have := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.isHomogeneous_apply_of_isCube hCubeGradingDetermined hcube' hcube κ.symm e.symm (fun f => by rw [← hi]; simp)
      (fun a' => by have := hv (e.symm a'); rw [Equiv.apply_symm_apply] at this; rw [← this]; simp) h
    simpa using this

end Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
