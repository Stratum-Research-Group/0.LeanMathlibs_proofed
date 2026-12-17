import Desingularization.SemistableReduction.LocalDominatingModels.GaussNormBoundsIdealOperations
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.RestrictionInRoundSpace
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.ExistsRoundDecreasingCodim
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {z : Subalgebra k K} {u : Desingularization.LogRegularModels.SeminormPoint k K}
  (τ : K →ₐ[k] MvPowerSeries σ K)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_mulIdeal (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hN : IsNoetherianRing z) (hu : u.HasCenter z) {R₀ : Subalgebra k K}
    (hR₀ : ∀ r ∈ R₀, HasCoeffsIn (z : Set K) (τ r)) {X Y : Desingularization.LogRegularModels.IdealSheaf k K} {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂)
    (hX : ∀ x ∈ X R₀, MapsIntoWithGaussNormLE z u τ t₁ x) (hY : ∀ y ∈ Y R₀, MapsIntoWithGaussNormLE z u τ t₂ y) :
    ∀ f ∈ mulIdeal X Y R₀, MapsIntoWithGaussNormLE z u τ (t₁ * t₂) f := by
  apply _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_of_mem_spanIn τ FC hN hu hR₀ (mul_nonneg h₁ h₂)
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_mul τ FC hN hu (hX x hx) (hY y hy)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_addIdeal (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hN : IsNoetherianRing z) (hu : u.HasCenter z) {R₀ : Subalgebra k K}
    (hR₀ : ∀ r ∈ R₀, HasCoeffsIn (z : Set K) (τ r)) {X Y : Desingularization.LogRegularModels.IdealSheaf k K} {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁)
    (hX : ∀ x ∈ X R₀, MapsIntoWithGaussNormLE z u τ t₁ x) (hY : ∀ y ∈ Y R₀, MapsIntoWithGaussNormLE z u τ t₂ y) :
    ∀ f ∈ addIdeal X Y R₀, MapsIntoWithGaussNormLE z u τ (max t₁ t₂) f := by
  apply _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_of_mem_spanIn τ FC hN hu hR₀ (le_max_of_le_left h₁)
  rintro x (hx | hx)
  · exact mapsIntoWithGaussNormLE_mono τ (le_max_left _ _) (hX x hx)
  · exact mapsIntoWithGaussNormLE_mono τ (le_max_right _ _) (hY x hx)

end

section
variable {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_idealNorm_of_ballSup_le (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N)
    {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) {V : Desingularization.LogRegularModels.Model k A.K} (hVs : V ⊆ Desingularization.LogRegularModels.normalizedBlowup A.space s) {y : Subalgebra k A.K} (hyV : y ∈ V)
    {p : LocalPresentation k B.K} (hp : IsBallPresentation i A.uniformizerIdeal y ![T] T p)
    {z : Subalgebra k B.K} (hzPt : BirationalAlgebra.IsPoint z) (hyz : Desingularization.LogRegularModels.Dominates z (y.map i)) (hTz : T ∈ z)
    {u : Desingularization.LogRegularModels.SeminormPoint k B.K} (huz : u.HasCenter z) {w : Desingularization.LogRegularModels.SeminormPoint k A.K} (hr : IsRestriction i u w) (hw : w ∈ A.F.tube A.space)
    (hΛ1 : u.v T ≤ 1)
    {R₀ : Subalgebra k B.K} (hR₀ : R₀ ∈ B.space) (hR₀z : Desingularization.LogRegularModels.Dominates z R₀) {R₁ : Subalgebra k A.K} (hR₁ : R₁ ∈ A.space)
    (h01 : Desingularization.LogRegularModels.Dominates R₀ (R₁.map i)) {t : Desingularization.LogRegularModels.IdealSheaf k A.K} (ht : A.IsStable t) (hbd : ballSup A.F s t (u.v T) w ≤ A.idealNorm t w) :
    ∀ x ∈ t R₁, MapsIntoWithGaussNormLE z u p.τ (A.idealNorm t w) (i x) := by
  intro x hx
  have hyPt : BirationalAlgebra.IsPoint y := isPoint_of_mem_of_isNormalVariety L.var (L.normalizedBlowupChartDescription.var A.F.var hs.1.1).1 (hVs hyV)
  have hzl : BirationalAlgebra.IsLocalSubalgebra z := (L.base.pt hzPt).1
  obtain ⟨c, τ₀, e, hτ0, hτT, hkeep, hcoef⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.exists_logCoordinates_of_isBallPresentation L FC i A.uniformizerIdeal hyPt hp
  have hy1 := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.dominates_of_mem_normalizedBlowup L (hVs hyV) hzl hyz hR₁ (dominates_trans hR₀z h01)
  have hxR₁ : x ∈ R₁ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.apply_subset_of_isCoherentIdeal L A.F.var ht.1.1 hR₁ hx
  refine ⟨_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.hasCoeffsIn_expand_of_isBallPresentation L FC Fm hcube (hVs hyV) hyPt hp hzPt hyz hR₀ hR₀z (i x)
    (h01.1 ((apply_mem_map_iff (i := i)).2 hxR₁)), ?_⟩
  have hCn : IsCenterOnNormalizedBlowup A.F s w y := ⟨hVs hyV, hasCenter_of_isRestriction hr huz hyz⟩
  have htay := (C.taylorExpansion A.K A.j A.F s t hs.1 ht.1 w hw y hCn c τ₀ hτ0 hτT).2 (u.v T) (u.nonneg T) hΛ1
  have hxp : x ∈ Desingularization.LogRegularModels.pullback A.space t y := mem_spanIn_of_mem ⟨R₁, hR₁, hy1, hx⟩
  unfold Desingularization.SemistableReduction.BallPresentations.gaussNorm
  apply ciSup_le
  intro d
  have hcy := hkeep x (hy1.1 hxR₁) (Finsupp.equivMapDomain e d)
  have hciz : i (coeff (Finsupp.equivMapDomain e d) (τ₀ x)) ∈ z := hyz.1 ((apply_mem_map_iff (i := i)).2 hcy)
  rw [hcoef, u.mul _ (u.R.pow_mem (huz.1 hTz) _) _ (huz.1 hciz), toFun_pow u (huz.1 hTz), ← hr.2]
  have := htay.1 x hxp (Finsupp.equivMapDomain e d)
  rw [degree_equivMapDomain] at this
  rw [mul_comm]
  exact this.trans hbd
end

end Desingularization.SemistableReduction.Cubes.ExistsRoundDecreasingCodim
