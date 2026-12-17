import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmplenessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.CartierPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.TowerCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IdealSheafPullbackPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.NormalizedBlowupOfUnitIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmpleOfInvertible
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.descent_ideal_eq {p : ℕ} [Fact p.Prime] {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (E1 E2 : ℕ → ℕ) (m : ℕ) :
    D.centerIdealProduct ⟨fun j => m * E1 j, E2, 0, 0⟩ =
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.exceptionalProduct D.U.T2 D.U.K2 E2 κ.L') * (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.exceptionalProduct D.U.T1 D.U.K1 E1 κ.L).comap D.U.ι).comap (D.U.T2.toBase κ.L')) ^ m).comap
        D.U.Ifff.subschemeι := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.centerIdealProduct _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.exceptionalProduct
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.idealSheaf_comap_mul, mul_comm]
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.comap_prod, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.idealSheaf_comap_pow, ← Scheme.IdealSheafData.comap_comp, ← Finset.prod_pow, ← pow_mul]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_comm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.tower_ideal_ample_of_invertible_of_cartier_pullback (p : ℕ) [Fact p.Prime] (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.NormalizedBlowupAmple.{u}) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmpleComposes.{u}) (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmpleRestrictsToOpen.{u})
    (hCl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmpleRestrictsToClosed.{u}) (hCa : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmpleCancelsSeparated.{u}) (hEC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.NormalizedBlowupPullsBackCartier.{u}) (hInv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.DescentIdealInvertible.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.DescentLineBundleRelativelyAmple.{u} p := by
  intro Tr hTr κ E hFl hAdm D h0
  have h0' := h0
  obtain ⟨-, hOK, -, -, hRun, hν, hφ, -⟩ := h0'
  obtain ⟨he0, -, -, -, -, -, hT1, hι, -, -, -, -, hT2, -⟩ := hRun
  obtain ⟨-, -, -, hL, hL', -⟩ := hOK
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.isNoetherian_setup D.U.X0
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.isNoetherian_setup D.U.firstOpen
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.isNoetherian_setup (D.U.T1.level κ.L).2
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.isNoetherian_setup (D.U.T2.level κ.L').2
  have hN1 : ∀ j < κ.L, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (D.U.T1.ν j) (D.U.K1 j) := fun j hj => (hT1 j hj).2.2.2.2.1
  have hN2 : ∀ j < κ.L', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (D.U.T2.ν j) (D.U.K2 j) := fun j hj => (hT2 j hj).2.2.2.2.1
  obtain ⟨E1, hE1, hA1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.exists_ample_exceptionalProduct hA hC hEC D.U.T1 D.U.K1 κ.L hN1 κ.L (by omega) le_rfl
  obtain ⟨E2, hE2, hA2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.exists_ample_exceptionalProduct hA hC hEC D.U.T2 D.U.K2 κ.L' hN2 κ.L' (by omega) le_rfl
  have : IsOpenImmersion D.U.ι := hι
  have hA1' := hO _ _ _ D.U.ι (D.U.T1.toBase κ.L) _ inferInstance hA1
  have hec := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.isEffectiveCartier_comap_tower hEC D.U.T2 D.U.K2 κ.L' hN2 _ hA1'.1 κ.L' le_rfl
  obtain ⟨m, hm, hA3⟩ := hC _ _ _ (D.U.T2.toBase κ.L') (D.U.ι ≫ D.U.T1.toBase κ.L) _ _ hA2 hA1' hec
  have hLL := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.descent_ideal_eq D E1 E2 m
  have hA4 := hCl _ _ _ D.U.Ifff.subschemeι _ _
    (by rw [← hLL]; exact hInv Tr hTr κ E hFl hAdm D h0 _) hA3
  rw [← hLL] at hA4
  have : IsIso D.U.e0 := he0
  obtain ⟨-, -, hsep, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.finiteType_quasiCompact_separated_normal_of_normalizedBlowup_unitIdeal hν
  have : IsSeparated D.ν := hsep
  have hcomp : D.φ ≫ (D.ν ≫ D.Er.I.subschemeι ≫ inv D.U.e0) =
      D.U.Ifff.subschemeι ≫ D.U.T2.toBase κ.L' ≫ D.U.ι ≫ D.U.T1.toBase κ.L := by
    rw [← Category.assoc D.ν, ← Category.assoc D.φ, ← Category.assoc D.φ, Category.assoc D.φ, hφ]
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.secondTowerToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstOpenToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstTowerToBase]
  rw [← hcomp] at hA4
  have : QuasiCompact (D.φ ≫ (D.ν ≫ D.Er.I.subschemeι ≫ inv D.U.e0)) := hA4.2.1
  have hqc : QuasiCompact D.φ := QuasiCompact.of_comp D.φ (D.ν ≫ D.Er.I.subschemeι ≫ inv D.U.e0)
  refine ⟨fun j => m * E1 j, E2, fun j => ?_, hE2, hCa _ _ _ D.φ _ _ inferInstance hqc hA4⟩
  have := hE1 j
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.tower_ideal_ample_of_invertible (p : ℕ) [Fact p.Prime] (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.NormalizedBlowupAmple.{u}) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmpleComposes.{u}) (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmpleRestrictsToOpen.{u})
    (hCl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmpleRestrictsToClosed.{u}) (hCa : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmpleCancelsSeparated.{u}) (hInv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.DescentIdealInvertible.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.DescentLineBundleRelativelyAmple.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.tower_ideal_ample_of_invertible_of_cartier_pullback p hA hC hO hCl hCa _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.cartier_pullback_normalizedBlowup hInv

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmpleOfInvertible
