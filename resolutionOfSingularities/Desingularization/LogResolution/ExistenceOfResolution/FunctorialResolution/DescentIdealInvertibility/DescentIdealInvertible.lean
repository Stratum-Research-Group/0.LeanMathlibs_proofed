import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmplenessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.CartierPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.TowerCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.CartierOfSupport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.TowerCartierComaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.TowerSupports
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.DescentIdealInvertible
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.descent_ideal_invertible (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.DescentIdealInvertible.{u} p := by
  intro Tr _ κ E _ _ D h0 δ
  obtain ⟨-, -, -, -, hRun, -⟩ := h0
  obtain ⟨-, -, -, hTm0, -, -, hT1, hι, hMor, -, -, -, hT2, hsat⟩ := hRun
  have : IsOpenImmersion D.U.ι := hι
  set Y := (D.U.T2.level κ.L').2.V
  have hN1 : ∀ j < κ.L, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (D.U.T1.ν j) (D.U.K1 j) := fun j hj => (hT1 j hj).2.2.2.2.1
  have hN2 : ∀ j < κ.L', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (D.U.T2.ν j) (D.U.K2 j) := fun j hj => (hT2 j hj).2.2.2.2.1
  have hsat' : ∀ (W : Y.affineOpens) (g : Γ(Y, W.1)),
      Y.presheaf.map (homOfLE le_top).op (D.U.secondTowerToBase.appTop D.Er.T') * g ∈ D.U.Ifff.ideal W →
        g ∈ D.U.Ifff.ideal W := by
    intro W g hg
    obtain ⟨k, hk⟩ := (hsat W _).1 hg
    refine (hsat W g).2 ⟨k + 1, ?_⟩
    rw [pow_succ, mul_assoc]
    exact hk
  have hTmL : (D.U.T1.level κ.L).2.Tm =
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {D.Er.T'})).comap
        (D.U.T1.toBase κ.L ≫ D.U.e0) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.tower_boundaryDivisor_eq_comap hT1 κ.L le_rfl, hTm0, ← Scheme.IdealSheafData.comap_comp]
  have hTmV : D.U.firstOpen.Tm =
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {D.Er.T'})).comap D.U.firstOpenToBase := by
    rw [hMor.2.1, hTmL, ← Scheme.IdealSheafData.comap_comp]
    rfl
  have f1 : ∀ j : Fin κ.L, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((D.U.K1 j).comap
      (D.U.Ifff.subschemeι ≫ D.U.T2.toBase κ.L' ≫ D.U.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap D.U.T1 κ.L j j.2.le)) := by
    intro j
    rw [Scheme.IdealSheafData.comap_comp]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.isEffectiveCartier_of_support_in_zeroLocus D.U.Ifff _ (D.U.secondTowerToBase.appTop D.Er.T') ?_ ?_ hsat'
    · rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.isEffectiveCartier_comap_tower _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.cartier_pullback_normalizedBlowup D.U.T2 D.U.K2 κ.L' hN2 _
        (_root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_of_isOpenImmersion
          (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.isEffectiveCartier_centre_comap D.U.T1 D.U.K1 κ.L hN1 j κ.L j.2 le_rfl) _) κ.L' le_rfl
    · have hg : (D.U.T2.toBase κ.L' ≫ D.U.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap D.U.T1 κ.L j j.2.le) ≫
          (D.U.T1.toBase j ≫ D.U.e0) = D.U.secondTowerToBase := by
        simp only [Category.assoc]
        rw [← Category.assoc (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap D.U.T1 κ.L j j.2.le), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.towerMap_comp_projection]
        rfl
      rw [← hg]
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.support_comap_subset_zeroLocus _ _ _ _ _ ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.tower_centre_support_subset hT1 j j.2)
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.tower_boundaryDivisor_eq_comap hT1 j j.2.le, hTm0, ← Scheme.IdealSheafData.comap_comp]
  have f2 : ∀ j : Fin κ.L', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((D.U.K2 j).comap
      (D.U.Ifff.subschemeι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap D.U.T2 κ.L' j j.2.le)) := by
    intro j
    rw [Scheme.IdealSheafData.comap_comp]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.isEffectiveCartier_of_support_in_zeroLocus D.U.Ifff _ (D.U.secondTowerToBase.appTop D.Er.T')
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.isEffectiveCartier_centre_comap D.U.T2 D.U.K2 κ.L' hN2 j κ.L' j.2 le_rfl) ?_ hsat'
    have hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap D.U.T2 κ.L' j j.2.le ≫ (D.U.T2.toBase j ≫ D.U.firstOpenToBase) = D.U.secondTowerToBase := by
      rw [← Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.towerMap_comp_projection]
      rfl
    rw [← hg]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.support_comap_subset_zeroLocus _ _ _ _ _ ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.tower_centre_support_subset hT2 j j.2)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.tower_boundaryDivisor_eq_comap hT2 j j.2.le, hTmV, ← Scheme.IdealSheafData.comap_comp]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.centerIdealProduct
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.isEffectiveCartier_prod _ _ fun j => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_pow (f1 j) _)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.isEffectiveCartier_prod _ _ fun j => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_pow (f2 j) _)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.DescentIdealInvertible
