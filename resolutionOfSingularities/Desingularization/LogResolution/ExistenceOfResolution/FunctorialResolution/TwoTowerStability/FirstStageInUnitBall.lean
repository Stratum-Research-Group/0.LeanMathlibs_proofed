import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ValuationIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.ImagePointComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.StabilityConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.FirstStageInUnitBall
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.comap_eq_of_locally_eq {X Y : Scheme.{u}} (f : X ⟶ Y) (A B : Y.IdealSheafData)
    (h : ∀ x : X, ∃ W : Y.affineOpens, f.base x ∈ W.1 ∧ A.ideal W = B.ideal W) : A.comap f = B.comap f := by
  let ι := {V : X.affineOpens // ∃ W : Y.affineOpens, A.ideal W = B.ideal W ∧ V.1 ≤ f ⁻¹ᵁ W.1}
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (ι := ι) (fun i => i.1) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨W, hxW, hW⟩ := h x
    obtain ⟨V, hV, hxV, hVW⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
      (show x ∈ f ⁻¹ᵁ W.1 from hxW)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, W, hW, hVW⟩, hxV⟩
  · rintro ⟨V, W, hW, e⟩
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ f W V e,
      _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ f W V e]
    exact congrArg (Ideal.map _) hW

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.untiltIdealNorm_mono (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    {J J' : V.IdealSheafData} (h : J ≤ J') : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J' := by
  have hc := Scheme.IdealSheafData.comap_mono χ.c h
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_le Vp χ j J (s₀ := 0) (by rw [map_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.zero_mem_idealOfSpec _) ?_
  intro s hs
  obtain ⟨y, hy, hys⟩ := hs
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_le_untiltIdealNorm Vp χ j J' ⟨y, hc _ hy, hys⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.liftFunction_pow {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) {g : Γ(V, ⊤)} {Tl : χ.S} (h : χ.IsLiftOfSection g Tl) (k : ℕ) :
    χ.IsLiftOfSection (g ^ k) (Tl ^ k) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart.IsLiftOfSection at h ⊢
  rw [map_pow, map_pow, map_pow, h]

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.firstStageInUnitBall (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.FirstStageInUnitBall.{u} p := by
  intro Tr κ Er U _ _ hU O _ _ _ Vp _ _ χ' j' _ χ j _ hj ha hP
  have hrange := hU.2.2.2.2.2.2.2.2.2.1
  have hloc : ((Er.idealSupParamPow κ.N).comap U.firstTowerToBase).comap U.ι = ((Er.paramPowIdeal κ.N).comap U.firstTowerToBase).comap U.ι :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.comap_eq_of_locally_eq U.ι _ _ fun x => (hrange (U.ι.base x)).mp ⟨x, rfl⟩
  have e1 : U.firstOpenToBase = U.ι ≫ U.firstTowerToBase := rfl
  have hle : Er.I.comap U.firstOpenToBase ≤ (Er.paramPowIdeal κ.N).comap U.firstOpenToBase := by
    rw [e1, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, ← hloc]
    exact Scheme.IdealSheafData.comap_mono _ (Scheme.IdealSheafData.comap_mono _ le_sup_left)
  obtain ⟨Tl, hTl, -⟩ := ha
  have hpow := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.liftFunction_pow χ hTl (κ.N - 1)
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j Er.I ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (Er.paramPowIdeal κ.N) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.untiltIdealNorm_comap Vp U.firstOpenToBase Er.I χ' j' χ j hP,
      ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.untiltIdealNorm_comap Vp U.firstOpenToBase (Er.paramPowIdeal κ.N) χ' j' χ j hP]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.untiltIdealNorm_mono Vp χ' j' hle
  have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (Er.paramPowIdeal κ.N) ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (Tl ^ (κ.N - 1))) : ℝ) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.untiltIdealNorm_span_le Vp χ j (Er.boundaryFunction ^ (κ.N - 1)) hpow
  have h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (Tl ^ (κ.N - 1))) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j Er.boundaryFunction ^ (κ.N - 1) := by
    rw [map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_pow Vp hj.2]
    exact pow_le_pow_left₀ (by positivity) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.untiltNorm_lift_le_functionNorm Vp χ j Er.boundaryFunction hTl) _
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow
  exact h1.trans (h2.trans (by exact_mod_cast h3))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.FirstStageInUnitBall
