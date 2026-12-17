import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LogTaylorTranslationExistence
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeHasseNormBallSupEq
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_centers_of_isCube (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hCubeBlowupLiesOver : CubeBlowupLiesOver k) (hQF : CubePointRestriction k) (hQP : CubePullbackIdeals k)
    {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N)
    {s : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) {u : GlobalPresentations.SeminormPoint k B.K} (hu : u ∈ B.F.tube B.space) {w : GlobalPresentations.SeminormPoint k A.K}
    (hr : IsRestriction i u w) (hGd : IsLogRegularAtCenter A.F s w) (J : IdealSheaf k A.K) (hJ : IsCoherentIdeal A.space J) {R' : Subalgebra k B.K}
    (hR' : IsCenterOnBlowup B.F (pullbackIdeal i A.space s) u R') :
    ∃ y g, IsCenterOnBlowup A.F s w y ∧ IsLogRegular (pullback A.F.X A.F.π) y ∧ (∀ R, IsCenterOnBlowup A.F s w R → R = y) ∧ IsPoint y ∧ IsPoint R' ∧
      g ∈ y ∧ g ≠ 0 ∧ pullback A.F.X A.F.π y = spanIn y {g} ∧ R' ∈ spec (cubeChartOfGenerator i y g v N) ∧ Dominates R' (y.map i) ∧
      (∀ a ∈ y, i a ∈ R') ∧ pullback B.F.X B.F.π R' = spanIn R' {i g} ∧
      pullback B.F.X (pullbackIdeal i A.space J) R' = spanIn R' (i '' pullback A.F.X J y) ∧ pullback A.F.X J y ⊆ y := by
  have hX := hc.X_eq
  have qv : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  have hR'n : R' ∈ normalizedBlowup (monomialCube i A.F.X A.F.π v N) (pullbackIdeal i A.F.X s) := by rw [← hX]; exact hR'.1
  obtain ⟨y, hy, hdom, huniq, ⟨g, hg, hg0, hπy, hspec⟩, hpull⟩ := hCubeBlowupLiesOver i ι v N A.F qv A.pp s hs R' hR'n
  obtain ⟨w₀, -, hr₀, -, -, hcn⟩ := hQF A B i ι v N hc u hu
  rw [eq_of_isRestriction hr₀ hr] at hcn
  have hcen : ∀ R, IsCenterOnBlowup A.F s w R → R = y := fun R hR => huniq R hR.1 (hcn s hs R R' hR hR')
  obtain ⟨R₀, hR₀, hgood⟩ := hGd
  have := hcen R₀ hR₀
  subst this
  have hyR : ∀ a ∈ R₀, i a ∈ R' := fun a ha => hdom.1 (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩)
  have hvarY := (hN.var A.F.var hs.1).1
  have hQPa := hQP i ι v N A.F qv A.pp
  have hidl' : IsCoherentIdeal B.F.X (pullbackIdeal i A.space s) := by rw [hX]; exact (hQPa.2 s hs.1).1
  have hvarB := (hN.var B.F.var hidl').1
  refine ⟨R₀, g, hR₀, hgood, hcen, isPoint_of_mem_of_isNormalSeparatedVariety hV hvarY hR₀.1, isPoint_of_mem_of_isNormalSeparatedVariety hV hvarB hR'.1, hg, hg0, hπy, hspec, hdom, hyR,
    ?_, ?_, pullback_subset _ _ (ideal_subset_of_isCoherentIdeal hV A.F.var hJ) _⟩
  · rw [pullback_congr B.F.X hc.π_eq, hX, hpull A.F.π, hπy, spanIn_image_spanIn i R₀ R' {g} hyR, Set.image_singleton]
  · rw [hX]; exact hpull J

def TaylorCoeffWeightedBound {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : TorusVarietyWithBoundary k K j) (s J : IdealSheaf k K) (w : GlobalPresentations.SeminormPoint k K)
    (φ : ℕ → ℝ) (M : ℝ) : Prop :=
  ∀ R, IsCenterOnBlowup F s w R → ∀ (L : LogCoordinates R (pullback F.X F.π R))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K), (∀ f, constantCoeff (τ f) = f) → IsLogTaylorTranslation L 1 τ →
    ∀ f ∈ pullback F.X J R, ∀ d, w.v (coeff d (τ f)) * φ (Finsupp.degree d) ≤ M

theorem taylorCoeffWeightedBound_pullbackIdeal (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hCubeBlowupLiesOver : CubeBlowupLiesOver k) (hQF : CubePointRestriction k) (hQP : CubePullbackIdeals k) (hCubeTaylorMapsSubstitution : CubeTaylorMapsSubstitution k)
    (hT : LogCharts.TaylorMapExistsUniqueAtPoint k) (hBallTranslationProperties : BallTranslationProperties k)
    {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N)
    {s : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) {u : GlobalPresentations.SeminormPoint k B.K} (hu : u ∈ B.F.tube B.space) {w : GlobalPresentations.SeminormPoint k A.K}
    (hr : IsRestriction i u w) (hGd : IsLogRegularAtCenter A.F s w) (J : IdealSheaf k A.K) (hJ : IsCoherentIdeal A.space J)
    {φ : ℕ → ℝ} (hφ : Antitone φ) (hφ0 : ∀ e, 0 ≤ φ e) {M : ℝ} (hM : 0 ≤ M) (h : TaylorCoeffWeightedBound A.F s J w φ M) :
    TaylorCoeffWeightedBound B.F (pullbackIdeal i A.space s) (pullbackIdeal i A.space J) u φ M := by
  intro R' hR' L' τ' h0' h1' f' hf' d'
  obtain ⟨y, g, hy, hgood, -, hpy, hpR', hg, hg0, hπy, hspec, hdom, hyR, hπ', hJ', hPy⟩ :=
    exists_centers_of_isCube hV hN hCubeBlowupLiesOver hQF hQP hc hs hu hr hGd J hJ hR'
  have qv : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  obtain ⟨L⟩ := hgood
  obtain ⟨τ, h0, h1⟩ := exists_isLogTaylorTranslation hT _ y hpy L
  obtain ⟨⟨c, hcc, hsub⟩, -⟩ := hCubeTaylorMapsSubstitution i ι v N y (pullback A.F.X A.F.π) g (pullback B.F.X B.F.π) qv hpy hg hg0 hπy R' hspec hdom
    hπ' L L' τ τ' h0 h1 h0' h1'
  have hk := hasCoeffsIn_of_isLogTaylorTranslation hT _ y hpy L τ h0 h1
  have hk' := hasCoeffsIn_of_isLogTaylorTranslation hT _ R' hpR' L' τ' h0' h1'
  rw [hJ'] at hf'
  exact extension_weightedTaylorCoeff_le_of_le hBallTranslationProperties i hr hR'.2 hyR τ τ' hk hk' c hcc hsub hPy hφ hφ0 hM (h y hy L τ h0 h1) f' hf' d'

theorem taylorCoeffWeightedBound_of_pullbackIdeal (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hCubeBlowupLiesOver : CubeBlowupLiesOver k) (hQF : CubePointRestriction k) (hQP : CubePullbackIdeals k) (hCubeTaylorMapsSubstitution : CubeTaylorMapsSubstitution k) (hCubeTubeGoodOfGood : CubeTubeGoodOfGood k)
    (hT : LogCharts.TaylorMapExistsUniqueAtPoint k) (hBallTranslationProperties : BallTranslationProperties k)
    {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N)
    {s : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) {u : GlobalPresentations.SeminormPoint k B.K} (hu : u ∈ B.F.tube B.space) {w : GlobalPresentations.SeminormPoint k A.K}
    (hr : IsRestriction i u w) (hGd : IsLogRegularAtCenter A.F s w) (J : IdealSheaf k A.K) (hJ : IsCoherentIdeal A.space J)
    {φ : ℕ → ℝ} (hφ : Antitone φ) (hφ0 : ∀ e, 0 ≤ φ e) {M : ℝ} (hM : 0 ≤ M)
    (h : TaylorCoeffWeightedBound B.F (pullbackIdeal i A.space s) (pullbackIdeal i A.space J) u φ M) : TaylorCoeffWeightedBound A.F s J w φ M := by
  intro R hR L τ h0 h1 f hf d
  obtain ⟨R', hR', hgood'⟩ := hCubeTubeGoodOfGood A B i ι v N hc s hs u hu w hr hGd
  obtain ⟨y, g, -, -, hcen, hpy, hpR', hg, hg0, hπy, hspec, hdom, hyR, hπ', hJ', hPy⟩ :=
    exists_centers_of_isCube hV hN hCubeBlowupLiesOver hQF hQP hc hs hu hr hGd J hJ hR'
  have := hcen R hR
  subst this
  have qv : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  obtain ⟨L'⟩ := hgood'
  obtain ⟨τ', h0', h1'⟩ := exists_isLogTaylorTranslation hT _ R' hpR' L'
  obtain ⟨-, ⟨c, hcc, hsub⟩⟩ := hCubeTaylorMapsSubstitution i ι v N R (pullback A.F.X A.F.π) g (pullback B.F.X B.F.π) qv hpy hg hg0 hπy R' hspec hdom
    hπ' L L' τ τ' h0 h1 h0' h1'
  have hk' := hasCoeffsIn_of_isLogTaylorTranslation hT _ R' hpR' L' τ' h0' h1'
  refine weightedTaylorCoeff_le_of_extension_le hBallTranslationProperties i hr hR'.2 hyR τ τ' hk' c hcc hsub hPy hφ hφ0 hM ?_ f hf d
  intro f' hf' d'
  rw [← hJ'] at hf'
  exact h R' hR' L' τ' h0' h1' f' hf' d'

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeHasseNormBallSupEq
