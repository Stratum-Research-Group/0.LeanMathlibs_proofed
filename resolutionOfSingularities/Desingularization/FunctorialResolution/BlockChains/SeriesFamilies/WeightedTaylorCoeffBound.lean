import Desingularization.SemistableReduction.SeriesFamilies.WeightedTaylorCoeffBound
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallPresentations
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeRestrictionDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeHasseNormsBallSupremaEq
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeHasseNormsBallSupremaEq.exists_centers_of_isCube (hV : NormalVarietyProperties k) (hN : NormalizedBlowupChartDescription k) (hCubeBlowupLiesOverBlowup : CubeBlowupLiesOverBlowup k) (hQF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeRestrictionOfPoints k) (hQP : CubePullbackIdeals k)
    {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N)
    {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) {u : Desingularization.LogRegularModels.SeminormPoint k B.K} (hu : u ∈ B.F.tube B.space) {w : Desingularization.LogRegularModels.SeminormPoint k A.K}
    (hr : IsRestriction i u w) (hGd : IsLogRegularAtCenterOnBlowup A.F s w) (J : Desingularization.LogRegularModels.IdealSheaf k A.K) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J) {R' : Subalgebra k B.K}
    (hR' : IsCenterOnNormalizedBlowup B.F (pullAlong i A.space s) u R') :
    ∃ y g, IsCenterOnNormalizedBlowup A.F s w y ∧ Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback A.F.X A.F.π) y ∧ (∀ R, IsCenterOnNormalizedBlowup A.F s w R → R = y) ∧ IsPoint y ∧ IsPoint R' ∧
      g ∈ y ∧ g ≠ 0 ∧ Desingularization.LogRegularModels.pullback A.F.X A.F.π y = Desingularization.LogRegularModels.spanIn y {g} ∧ R' ∈ Desingularization.LogRegularModels.spec (cubeChartOfGenerator i y g v N) ∧ Desingularization.LogRegularModels.Dominates R' (y.map i) ∧
      (∀ a ∈ y, i a ∈ R') ∧ Desingularization.LogRegularModels.pullback B.F.X B.F.π R' = Desingularization.LogRegularModels.spanIn R' {i g} ∧
      Desingularization.LogRegularModels.pullback B.F.X (pullAlong i A.space J) R' = Desingularization.LogRegularModels.spanIn R' (i '' Desingularization.LogRegularModels.pullback A.F.X J y) ∧ Desingularization.LogRegularModels.pullback A.F.X J y ⊆ y := by
  have hX := hc.X_eq
  have qv : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  have hR'n : R' ∈ Desingularization.LogRegularModels.normalizedBlowup (cubeExtensionSpace i A.F.X A.F.π v N) (pullAlong i A.F.X s) := by rw [← hX]; exact hR'.1
  obtain ⟨y, hy, hdom, huniq, ⟨g, hg, hg0, hπy, hspec⟩, hpull⟩ := hCubeBlowupLiesOverBlowup i ι v N A.F qv A.pp s hs R' hR'n
  obtain ⟨w₀, -, hr₀, -, -, hcn⟩ := hQF A B i ι v N hc u hu
  rw [eq_of_isRestriction hr₀ hr] at hcn
  have hcen : ∀ R, IsCenterOnNormalizedBlowup A.F s w R → R = y := fun R hR => huniq R hR.1 (hcn s hs R R' hR hR')
  obtain ⟨R₀, hR₀, hgood⟩ := hGd
  have := hcen R₀ hR₀
  subst this
  have hyR : ∀ a ∈ R₀, i a ∈ R' := fun a ha => hdom.1 (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩)
  have hvarY := (hN.var A.F.var hs.1).1
  have hQPa := hQP i ι v N A.F qv A.pp
  have hidl' : Desingularization.LogRegularModels.IsCoherentIdeal B.F.X (pullAlong i A.space s) := by rw [hX]; exact (hQPa.2 s hs.1).1
  have hvarB := (hN.var B.F.var hidl').1
  refine ⟨R₀, g, hR₀, hgood, hcen, isPoint_of_mem_variety hV hvarY hR₀.1, isPoint_of_mem_variety hV hvarB hR'.1, hg, hg0, hπy, hspec, hdom, hyR,
    ?_, ?_, pull_subset _ _ (subset_of_isIdealSheaf hV A.F.var hJ) _⟩
  · rw [pull_congr B.F.X hc.π_eq, hX, hpull A.F.π, hπy, spanIn_image_spanIn i R₀ R' {g} hyR, Set.image_singleton]
  · rw [hX]; exact hpull J

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeHasseNormsBallSupremaEq.isWeightedTaylorCoeffBound_pullAlong (hV : NormalVarietyProperties k) (hN : NormalizedBlowupChartDescription k) (hCubeBlowupLiesOverBlowup : CubeBlowupLiesOverBlowup k) (hQF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeRestrictionOfPoints k) (hQP : CubePullbackIdeals k) (hCubeTaylorMapsSubstitution : CubeTaylorMapsSubstitution k)
    (hT : LogCharts.ExistsUniqueTaylorMapAtPoint k) (hLogChartBallPresentation : LogChartBallPresentationProperties k)
    {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N)
    {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) {u : Desingularization.LogRegularModels.SeminormPoint k B.K} (hu : u ∈ B.F.tube B.space) {w : Desingularization.LogRegularModels.SeminormPoint k A.K}
    (hr : IsRestriction i u w) (hGd : IsLogRegularAtCenterOnBlowup A.F s w) (J : Desingularization.LogRegularModels.IdealSheaf k A.K) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J)
    {φ : ℕ → ℝ} (hφ : Antitone φ) (hφ0 : ∀ e, 0 ≤ φ e) {M : ℝ} (hM : 0 ≤ M) (h : IsWeightedTaylorCoeffBound A.F s J w φ M) :
    IsWeightedTaylorCoeffBound B.F (pullAlong i A.space s) (pullAlong i A.space J) u φ M := by
  intro R' hR' L' τ' h0' h1' f' hf' d'
  obtain ⟨y, g, hy, hgood, -, hpy, hpR', hg, hg0, hπy, hspec, hdom, hyR, hπ', hJ', hPy⟩ :=
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeHasseNormsBallSupremaEq.exists_centers_of_isCube hV hN hCubeBlowupLiesOverBlowup hQF hQP hc hs hu hr hGd J hJ hR'
  have qv : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  obtain ⟨L⟩ := hgood
  obtain ⟨τ, h0, h1⟩ := exists_taylorMap hT _ y hpy L
  obtain ⟨⟨c, hcc, hsub⟩, -⟩ := hCubeTaylorMapsSubstitution i ι v N y (Desingularization.LogRegularModels.pullback A.F.X A.F.π) g (Desingularization.LogRegularModels.pullback B.F.X B.F.π) qv hpy hg hg0 hπy R' hspec hdom
    hπ' L L' τ τ' h0 h1 h0' h1'
  have hk := hasCoeffsIn_taylorMap hT _ y hpy L τ h0 h1
  have hk' := hasCoeffsIn_taylorMap hT _ R' hpR' L' τ' h0' h1'
  rw [hJ'] at hf'
  exact v_coeff_mul_le_on_extension_of_bound hLogChartBallPresentation i hr hR'.2 hyR τ τ' hk hk' c hcc hsub hPy hφ hφ0 hM (h y hy L τ h0 h1) f' hf' d'

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeHasseNormsBallSupremaEq.isWeightedTaylorCoeffBound_of_pullAlong (hV : NormalVarietyProperties k) (hN : NormalizedBlowupChartDescription k) (hCubeBlowupLiesOverBlowup : CubeBlowupLiesOverBlowup k) (hQF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeRestrictionOfPoints k) (hQP : CubePullbackIdeals k) (hCubeTaylorMapsSubstitution : CubeTaylorMapsSubstitution k) (hCubeGoodnessPullback : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeGoodnessPullback k)
    (hT : LogCharts.ExistsUniqueTaylorMapAtPoint k) (hLogChartBallPresentation : LogChartBallPresentationProperties k)
    {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N)
    {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) {u : Desingularization.LogRegularModels.SeminormPoint k B.K} (hu : u ∈ B.F.tube B.space) {w : Desingularization.LogRegularModels.SeminormPoint k A.K}
    (hr : IsRestriction i u w) (hGd : IsLogRegularAtCenterOnBlowup A.F s w) (J : Desingularization.LogRegularModels.IdealSheaf k A.K) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J)
    {φ : ℕ → ℝ} (hφ : Antitone φ) (hφ0 : ∀ e, 0 ≤ φ e) {M : ℝ} (hM : 0 ≤ M)
    (h : IsWeightedTaylorCoeffBound B.F (pullAlong i A.space s) (pullAlong i A.space J) u φ M) : IsWeightedTaylorCoeffBound A.F s J w φ M := by
  intro R hR L τ h0 h1 f hf d
  obtain ⟨R', hR', hgood'⟩ := hCubeGoodnessPullback A B i ι v N hc s hs u hu w hr hGd
  obtain ⟨y, g, -, -, hcen, hpy, hpR', hg, hg0, hπy, hspec, hdom, hyR, hπ', hJ', hPy⟩ :=
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeHasseNormsBallSupremaEq.exists_centers_of_isCube hV hN hCubeBlowupLiesOverBlowup hQF hQP hc hs hu hr hGd J hJ hR'
  have := hcen R hR
  subst this
  have qv : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  obtain ⟨L'⟩ := hgood'
  obtain ⟨τ', h0', h1'⟩ := exists_taylorMap hT _ R' hpR' L'
  obtain ⟨-, ⟨c, hcc, hsub⟩⟩ := hCubeTaylorMapsSubstitution i ι v N R (Desingularization.LogRegularModels.pullback A.F.X A.F.π) g (Desingularization.LogRegularModels.pullback B.F.X B.F.π) qv hpy hg hg0 hπy R' hspec hdom
    hπ' L L' τ τ' h0 h1 h0' h1'
  have hk' := hasCoeffsIn_taylorMap hT _ R' hpR' L' τ' h0' h1'
  refine v_coeff_mul_le_of_bound_on_extension hLogChartBallPresentation i hr hR'.2 hyR τ τ' hk' c hcc hsub hPy hφ hφ0 hM ?_ f hf d
  intro f' hf' d'
  rw [← hJ'] at hf'
  exact h R' hR' L' τ' h0' h1' f' hf' d'

end Desingularization.SemistableReduction.BallFamilies.CubeHasseNormsBallSupremaEq
