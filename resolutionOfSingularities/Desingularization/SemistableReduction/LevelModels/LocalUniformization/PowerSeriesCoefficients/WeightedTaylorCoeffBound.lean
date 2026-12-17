import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TaylorExpansion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePreservesHasseNormsAndBallSuprema
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem exists_isCenterOnModel_pullback_eq_span (hV : VarietyProperties vk) (hN : NormalizedBlowupProperties vk) (hCubeBlowupLiesOverBlowup : CubeBlowupLiesOverBlowup vk) (hQF : CubeRestrictionOfPoints vk) (hQP : CubePullbackIdeals vk)
    {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N)
    {s : IdealSheaf vk A.K} (hs : A.F.IsAdmissibleIdeal A.variety s) {u : GlobalPrincipalization.SeminormPoint vk B.K} (hu : u ∈ B.F.tube B.variety) {w : GlobalPrincipalization.SeminormPoint vk A.K}
    (hr : IsRestriction i u w) (hGd : HasLogCoordinatesAtCenter A.F s w) (J : IdealSheaf vk A.K) (hJ : IsCoherentIdealSheaf A.variety J) {R' : Subalgebra vk.integer B.K}
    (hR' : IsCenterOnModel B.F (pullbackIdeal i A.variety s) u R') :
    ∃ y g, IsCenterOnModel A.F s w y ∧ HasLogCoordinates (pullback A.F.X A.F.π) y ∧ (∀ R, IsCenterOnModel A.F s w R → R = y) ∧ IsPoint y ∧ IsPoint R' ∧
      g ∈ y ∧ g ≠ 0 ∧ pullback A.F.X A.F.π y = span y {g} ∧ R' ∈ spec (cubeChartOfGenerator i y g v N) ∧ Dominates R' (y.map (i.restrictScalars vk.integer)) ∧
      (∀ a ∈ y, i a ∈ R') ∧ pullback B.F.X B.F.π R' = span R' {i g} ∧
      pullback B.F.X (pullbackIdeal i A.variety J) R' = span R' (i '' pullback A.F.X J y) ∧ pullback A.F.X J y ⊆ y := by
  have hX := hc.X_eq
  have qv : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  have hR'n : R' ∈ normalizedBlowup (cubeModelSpace i A.F.X A.F.π v N) (pullbackIdeal i A.F.X s) := by
    rw [← hX]
    exact hR'.1
  obtain ⟨y, hy, hdom, huniq, ⟨g, hg, hg0, hπy, hspec⟩, hpull⟩ := hCubeBlowupLiesOverBlowup i ι v N A.F qv A.pp s hs R' hR'n
  obtain ⟨w₀, -, hr₀, -, -, hcn⟩ := hQF A B i ι v N hc u hu
  rw [eq_of_isRestr hr₀ hr] at hcn
  have hcen : ∀ R, IsCenterOnModel A.F s w R → R = y := fun R hR => huniq R hR.1 (hcn s hs R R' hR hR')
  obtain ⟨R₀, hR₀, hgood⟩ := hGd
  have := hcen R₀ hR₀
  subst this
  have hyR : ∀ a ∈ R₀, i a ∈ R' := fun a ha => hdom.1 (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩)
  have hvarY := (hN.var A.F.var hs.1).1
  have hQPa := hQP i ι v N A.F qv A.pp
  have hidl' : IsCoherentIdealSheaf B.F.X (pullbackIdeal i A.variety s) := by
    rw [hX]
    exact (hQPa.2 s hs.1).1
  have hvarB := (hN.var B.F.var hidl').1
  refine ⟨R₀, g, hR₀, hgood, hcen, isPoint_of_mem hV hvarY hR₀.1, isPoint_of_mem hV hvarB hR'.1, hg, hg0, hπy, hspec, hdom, hyR,
    ?_, ?_, pull_subset _ _ (idealSheaf_apply_subset hV A.F.var hJ) _⟩
  · rw [pull_congr B.F.X hc.π_eq, hX, hpull A.F.π, hπy, span_image_span i R₀ R' {g} hyR, Set.image_singleton]
  · rw [hX]
    exact hpull J

def WeightedTaylorCoeffBound {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) (s J : IdealSheaf vk K) (w : GlobalPrincipalization.SeminormPoint vk K)
    (φ : ℕ → ℝ) (M : ℝ) : Prop :=
  ∀ R, IsCenterOnModel F s w R → ∀ (L : LogCoordinates R (pullback F.X F.π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K), (∀ f, constantCoeff (τ f) = f) → IsLogTranslation L 1 τ →
    ∀ f ∈ pullback F.X J R, ∀ d, w.v (coeff d (τ f)) * φ (Finsupp.degree d) ≤ M

theorem bound_pullbackIdeal_of_bound (hV : VarietyProperties vk) (hN : NormalizedBlowupProperties vk) (hCubeBlowupLiesOverBlowup : CubeBlowupLiesOverBlowup vk) (hQF : CubeRestrictionOfPoints vk) (hQP : CubePullbackIdeals vk) (hCubeTaylorMapsSubstitution : CubeTaylorMapsSubstitution vk)
    (hT : LogCharts.TaylorMapExistsUnique vk) (hBallPresentationProperties : BallPresentationProperties vk)
    {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N)
    {s : IdealSheaf vk A.K} (hs : A.F.IsAdmissibleIdeal A.variety s) {u : GlobalPrincipalization.SeminormPoint vk B.K} (hu : u ∈ B.F.tube B.variety) {w : GlobalPrincipalization.SeminormPoint vk A.K}
    (hr : IsRestriction i u w) (hGd : HasLogCoordinatesAtCenter A.F s w) (J : IdealSheaf vk A.K) (hJ : IsCoherentIdealSheaf A.variety J)
    {φ : ℕ → ℝ} (hφ : Antitone φ) (hφ0 : ∀ e, 0 ≤ φ e) {M : ℝ} (hM : 0 ≤ M) (h : WeightedTaylorCoeffBound A.F s J w φ M) :
    WeightedTaylorCoeffBound B.F (pullbackIdeal i A.variety s) (pullbackIdeal i A.variety J) u φ M := by
  intro R' hR' L' τ' h0' h1' f' hf' d'
  obtain ⟨y, g, hy, hgood, -, hpy, hpR', hg, hg0, hπy, hspec, hdom, hyR, hπ', hJ', hPy⟩ :=
    exists_isCenterOnModel_pullback_eq_span hV hN hCubeBlowupLiesOverBlowup hQF hQP hc hs hu hr hGd J hJ hR'
  have qv : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  obtain ⟨L⟩ := hgood
  obtain ⟨τ, h0, h1⟩ := exists_taylor_expansion hT _ y hpy L
  obtain ⟨⟨c, hcc, hsub⟩, -⟩ := hCubeTaylorMapsSubstitution i ι v N y (pullback A.F.X A.F.π) g (pullback B.F.X B.F.π) qv hpy hg hg0 hπy R' hspec hdom
    hπ' L L' τ τ' h0 h1 h0' h1'
  have hk := coeffs_mem_of_isTaylor hT _ y hpy L τ h0 h1
  have hk' := coeffs_mem_of_isTaylor hT _ R' hpR' L' τ' h0' h1'
  rw [hJ'] at hf'
  exact v_coeff_mul_le_on_extension_of_bound hBallPresentationProperties i hr hR'.2 hyR τ τ' hk hk' c hcc hsub hPy hφ hφ0 hM (h y hy L τ h0 h1) f' hf' d'

theorem bound_of_bound_pullbackIdeal (hV : VarietyProperties vk) (hN : NormalizedBlowupProperties vk) (hCubeBlowupLiesOverBlowup : CubeBlowupLiesOverBlowup vk) (hQF : CubeRestrictionOfPoints vk) (hQP : CubePullbackIdeals vk) (hCubeTaylorMapsSubstitution : CubeTaylorMapsSubstitution vk) (hCubePreservesGood : CubePreservesGood vk)
    (hT : LogCharts.TaylorMapExistsUnique vk) (hBallPresentationProperties : BallPresentationProperties vk)
    {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N)
    {s : IdealSheaf vk A.K} (hs : A.F.IsAdmissibleIdeal A.variety s) {u : GlobalPrincipalization.SeminormPoint vk B.K} (hu : u ∈ B.F.tube B.variety) {w : GlobalPrincipalization.SeminormPoint vk A.K}
    (hr : IsRestriction i u w) (hGd : HasLogCoordinatesAtCenter A.F s w) (J : IdealSheaf vk A.K) (hJ : IsCoherentIdealSheaf A.variety J)
    {φ : ℕ → ℝ} (hφ : Antitone φ) (hφ0 : ∀ e, 0 ≤ φ e) {M : ℝ} (hM : 0 ≤ M)
    (h : WeightedTaylorCoeffBound B.F (pullbackIdeal i A.variety s) (pullbackIdeal i A.variety J) u φ M) : WeightedTaylorCoeffBound A.F s J w φ M := by
  intro R hR L τ h0 h1 f hf d
  obtain ⟨R', hR', hgood'⟩ := hCubePreservesGood A B i ι v N hc s hs u hu w hr hGd
  obtain ⟨y, g, -, -, hcen, hpy, hpR', hg, hg0, hπy, hspec, hdom, hyR, hπ', hJ', hPy⟩ :=
    exists_isCenterOnModel_pullback_eq_span hV hN hCubeBlowupLiesOverBlowup hQF hQP hc hs hu hr hGd J hJ hR'
  have := hcen R hR
  subst this
  have qv : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  obtain ⟨L'⟩ := hgood'
  obtain ⟨τ', h0', h1'⟩ := exists_taylor_expansion hT _ R' hpR' L'
  obtain ⟨-, ⟨c, hcc, hsub⟩⟩ := hCubeTaylorMapsSubstitution i ι v N R (pullback A.F.X A.F.π) g (pullback B.F.X B.F.π) qv hpy hg hg0 hπy R' hspec hdom
    hπ' L L' τ τ' h0 h1 h0' h1'
  have hk' := coeffs_mem_of_isTaylor hT _ R' hpR' L' τ' h0' h1'
  refine v_coeff_mul_le_of_bound_on_extension hBallPresentationProperties i hr hR'.2 hyR τ τ' hk' c hcc hsub hPy hφ hφ0 hM ?_ f hf d
  intro f' hf' d'
  rw [← hJ'] at hf'
  exact h R' hR' L' τ' h0' h1' f' hf' d'

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePreservesHasseNormsAndBallSuprema
