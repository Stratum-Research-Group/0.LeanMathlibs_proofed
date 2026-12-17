import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.ClosedSubschemeSquare
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.PullbackConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.PullbackOfComponents
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.comap_comap_factor {X X' W W' S S' : Scheme.{u}} (hY : X' ⟶ X) (i : X ⟶ W) (i' : X' ⟶ W') (g2 : W' ⟶ W)
    (hw : hY ≫ i = i' ≫ g2) (K : S.IdealSheafData) (K' : S'.IdealSheafData) (pk : W ⟶ S) (pk' : W' ⟶ S')
    (hK : K'.comap pk' = (K.comap pk).comap g2) :
    (K.comap (i ≫ pk)).comap hY = K'.comap (i' ≫ pk') := by
  calc (K.comap (i ≫ pk)).comap hY = K.comap (hY ≫ i ≫ pk) :=
        (Scheme.IdealSheafData.comap_comp _ _ _).symm
    _ = K.comap (i' ≫ g2 ≫ pk) := by rw [reassoc_of% hw]
    _ = ((K.comap pk).comap g2).comap i' := by
        rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    _ = K'.comap (i' ≫ pk') := by rw [← hK, Scheme.IdealSheafData.comap_comp]

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.fiber_pullback_of_components (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.RunCommutesWithPullback.{u} p) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.DescentMapUnique.{u} p) (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.WeightIdealsCommuteWithPullback.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.FiberIdealsCommuteWithPullback.{u} p := by
  intro Tr hTr κ δ E E' f D D' hE hE' hf hs hD hD' f' hT h hh hsq
  obtain ⟨g2, hg2, hI, hK1, hK2⟩ := hR Tr hTr κ δ E E' f D D' hE hE' hf hs hD hD' f' hT.1 hT.2.1
  obtain ⟨hY, hYsq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.closed_subscheme_pullback_square g2 D.U.Ifff D'.U.Ifff hI
  have hφ : D.φ ≫ D.ν ≫ D.Er.I.subschemeι = D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase := hD.2.2.2.2.2.2.1
  have hφ' : D'.φ ≫ D'.ν ≫ D'.Er.I.subschemeι = D'.U.Ifff.subschemeι ≫ D'.U.secondTowerToBase :=
    hD'.2.2.2.2.2.2.1
  have hY2 : hY ≫ D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase = D'.U.Ifff.subschemeι ≫ D'.U.secondTowerToBase ≫ f' := by
    rw [reassoc_of% hYsq.w, hg2.w]
  have hC : IsPullback h (D'.ν ≫ D'.Er.I.subschemeι) (D.ν ≫ D.Er.I.subschemeι) f' :=
    IsPullback.of_bot (by simpa only [Category.assoc] using hsq)
      (by simpa only [Category.assoc] using hh) hT.1
  have hcomm : hY ≫ D.φ = D'.φ ≫ h := by
    apply hP Tr hTr κ δ E E' D D' hE hE' hD hD'
    rw [Category.assoc, hφ, hY2, Category.assoc, hh, reassoc_of% hφ']
  have hA := hYsq.paste_vert hg2
  rw [← hφ, ← hφ'] at hA
  refine ⟨hY, IsPullback.of_bot hA hcomm hC, ?_, ?_⟩
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.centerIdealProduct
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_finset_prod,
      _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_finset_prod]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
      congr 1
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.comap_comap_factor hY _ _ g2 hYsq.w (D.U.K1 j) (D'.U.K1 j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.towerProjectionFirst D.U j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.towerProjectionFirst D'.U j)
        (hK1 j)).symm
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
      congr 1
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.comap_comap_factor hY _ _ g2 hYsq.w (D.U.K2 j) (D'.U.K2 j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.towerProjectionSecond D.U j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.towerProjectionSecond D'.U j)
        (hK2 j)).symm
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.weightIdealProduct
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_finset_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    exact hW Tr hTr κ δ E E' f D D' hE hE' hf hs hD hD' f' hT h hh hY
      (IsPullback.of_bot hA hcomm hC) hY2 l l.2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.PullbackOfComponents
