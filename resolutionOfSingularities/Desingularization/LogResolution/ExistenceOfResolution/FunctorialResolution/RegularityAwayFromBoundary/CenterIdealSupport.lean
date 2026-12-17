import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.SupportOperations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TowerSupport
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.CenterIdealSupport
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.zeroLocus_rootParam (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) :
    Er.EE.zeroLocus (U := ⊤) {Er.boundaryFunction} = Er.EE.zeroLocus (U := ⊤) {Er.T'} := by
  have e : Er.boundaryFunction = Er.T' ^ Er.r0 * Er.w := rfl
  have h0 : 0 < Er.r0 := Er.r0_pos
  rw [e, Scheme.zeroLocus_singleton, Scheme.zeroLocus_singleton, Scheme.basicOpen_mul,
    Scheme.basicOpen_pow (X := Er.EE) (f := Er.T') h0,
    Scheme.basicOpen_of_isUnit _ Er.w_unit]
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_centerIdealProduct_subset {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E}
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E D) :
    ((D.centerIdealProduct δ).support : Set D.U.Ifff.subscheme) ⊆
      (D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase).base ⁻¹' D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'} := by
  obtain ⟨-, -, -, -, hRun, -⟩ := hD
  obtain ⟨-, -, hπ0, -, -, -, hT1, -, hMorD, -, -, -, hT2, -⟩ := hRun
  have hX0 : (D.U.X0.π.support : Set D.U.X0.V) ⊆
      D.U.e0.base ⁻¹' D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'} := by
    rw [hπ0]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_comap_subset
    rw [Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.zeroLocus_rootParam]
  have hV1 : (D.U.firstOpen.π.support : Set D.U.firstOpen.V) ⊆
      (D.U.ι ≫ D.U.T1.toBase κ.L ≫ D.U.e0).base ⁻¹' D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'} := by
    rw [hMorD.1.2.1]
    intro x hx
    exact hX0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_comap_subset _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.tower_boundary_support_subset hT1 κ.L le_rfl) hx)
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.centerIdealProduct
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_mul_subset
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_prod_subset
    intro j
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_pow_subset
    intro y hy
    have h2 := hX0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_comap_subset _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.tower_center_support_subset hT1 j j.2) hy)
    have e : (D.U.Ifff.subschemeι ≫ D.U.T2.toBase κ.L' ≫ D.U.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap D.U.T1 κ.L j j.2.le) ≫
        D.U.T1.toBase j ≫ D.U.e0 = D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase := by
      simp only [Category.assoc]
      rw [← Category.assoc (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap D.U.T1 κ.L j j.2.le) (D.U.T1.toBase j) D.U.e0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.towerMap_comp_projection]
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.secondTowerToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstOpenToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstTowerToBase]
    rw [Set.mem_preimage, ← e]
    simpa only [Scheme.Hom.comp_apply, Set.mem_preimage] using h2
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_prod_subset
    intro j
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_pow_subset
    intro y hy
    have h2 := hV1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_comap_subset _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.tower_center_support_subset hT2 j j.2) hy)
    have e : (D.U.Ifff.subschemeι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap D.U.T2 κ.L' j j.2.le) ≫ D.U.T2.toBase j ≫
        D.U.ι ≫ D.U.T1.toBase κ.L ≫ D.U.e0 = D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase := by
      simp only [Category.assoc]
      rw [← Category.assoc (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap D.U.T2 κ.L' j j.2.le) (D.U.T2.toBase j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.towerMap_comp_projection]
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.secondTowerToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstOpenToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstTowerToBase]
    rw [Set.mem_preimage, ← e]
    simpa only [Scheme.Hom.comp_apply, Set.mem_preimage] using h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.CenterIdealSupport
