import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsBallStability
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.IntegralClosure
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.InvarianceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.SupportBounds
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosureSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralClosurePowIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalPowers
open AlgebraicGeometry CategoryTheory

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.support_integralClosurePow_subset {X : Scheme.{u}} (I : X.IdealSheafData) {D : ℕ} (hD : 0 < D) :
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow I D).support : Set X) ⊆ I.support := by
  intro x hx
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hx' :=
    (Scheme.IdealSheafData.mem_supportSet_iff_of_mem (I := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow I D) (U := ⟨U, hU⟩) hxU).mp hx
  refine (Scheme.IdealSheafData.mem_supportSet_iff_of_mem (I := I) (U := ⟨U, hU⟩) hxU).mpr ?_
  rw [Scheme.mem_zeroLocus_iff] at hx' ⊢
  intro f hf
  have h1 := hx' (f ^ D) (by
    rw [SetLike.mem_coe, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow_ideal]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.le_integralClosureIdeal _ (Ideal.pow_mem_pow hf D))
  rwa [Scheme.basicOpen_pow X f hD] at h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.isIntegrallyClosedIdealSheaf_integralClosurePow {X : Scheme.{u}} (I : X.IdealSheafData) (D : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow I D) := fun U => by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow_ideal]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.integrallyClosedIdeal_integralClosureIdeal _

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.effectiveCartierOfUntiltNormPowEq_of_integralClosure (p : ℕ) [Fact p.Prime] (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IntegrallyClosedIdealEqOfUntiltNormEq.{u} p) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.UntiltIdealNormIntegralClosurePow.{u} p)
    (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.EffectiveCartierOfIntegralClosurePowEq.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.EffectiveCartierOfUntiltNormPowEq.{u} p := by
  intro s X I J D hD hJ hJs hIs hN
  have hEq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow I D = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow J 1 := by
    refine hV X.V X.str X.π X.B X.crs _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.isIntegrallyClosedIdealSheaf_integralClosurePow I D) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.isIntegrallyClosedIdealSheaf_integralClosurePow J 1)
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.support_integralClosurePow_subset I hD).trans hIs) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.support_integralClosurePow_subset J one_pos).trans hJs) ?_
    intro O _ _ _ Vp hAC hF χ j hχ hj
    rw [hA X.V I D hD O Vp hAC hF χ j hj, hA X.V J 1 one_pos O Vp hAC hF χ j hj, pow_one]
    exact hN O Vp hAC hF χ j hχ hj
  exact hC X.V X.crs.2.2.2.2.1 I J D hD hJ hEq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.windowTowerComapIsEffectiveCartier_of_integralClosure (p : ℕ) [Fact p.Prime] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.TowerLastIdealNormEq.{u} p) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IntegrallyClosedIdealEqOfUntiltNormEq.{u} p)
    (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.UntiltIdealNormIntegralClosurePow.{u} p) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.EffectiveCartierOfIntegralClosurePowEq.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerComapIsEffectiveCartier.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.windowTowerComapIsEffectiveCartier_of_pow_eq p hN (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.effectiveCartierOfUntiltNormPowEq_of_integralClosure p hV hA hC) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.supOnBallsIdeal_ballStable p)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalPowers
