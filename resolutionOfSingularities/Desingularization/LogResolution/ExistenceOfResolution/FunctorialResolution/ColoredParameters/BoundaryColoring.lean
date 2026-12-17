import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredParameters.VanishingOnComponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.TransverseGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredParameters.BoundaryColoring
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredParameters.ParameterColoring (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) (x : (U.T2.level κ.L').2.V)
    (U0 : U.firstOpen.V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Er.EE p) (M : ℕ) (AA : Matrix (Fin M) (Fin χ.n) Γ(U.firstOpen.V, U0.1))
    (gv : Fin M → Γ(U.firstOpen.V, U0.1)) (τ : Γ(U.firstOpen.V, U0.1)) (Tl : χ.S) (g : Fin M → χ.S)
    (hx : (U.T2.toBase κ.L').base x ∈ U0.1) (_ : IsOpenImmersion χ.c)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart U.firstOpen.V p) (j' : χ'.S →+* WittVector p O) (hU : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j').base z ∈ U0.1)
    (φ0 : (U.T2.level κ.L').2.V.presheaf.stalk x →+* (WittVector p O ⧸ Ideal.span {j' (χ'.C.equation p)}))
    (j : χ.S →+* WittVector p O) (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.IsLiftSituation Tr κ Er U x U0 χ M AA gv τ Tl g hx O Vp χ' j' hU φ0 j Jg →
    ∀ ψ : (U.T2.level κ.L').2.V.presheaf.stalk x →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p), IsLocalHom ψ →
      Spec.map (CommRingCat.ofHom ψ) ≫ (U.T2.level κ.L').2.V.fromSpecStalk x ≫ U.secondTowerToBase = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg (j Tl ^ κ.N) →
    ∀ m (hxm : x ∈ (U.T2.level κ.L').2.B m) (k : ℕ) (z : Fin k → (U.T2.level κ.L').2.V.presheaf.stalk x)
      (σ : {n // x ∈ (U.T2.level κ.L').2.B n} → Fin k), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.IsCoordinateSystemAt (U.T2.level κ.L').2.V (U.T2.level κ.L').2.B x z σ →
      ∃ c : WittVector p O, ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {j (χ.C.equation p)}) c) ∧
        ψ (z (σ ⟨m, hxm⟩)) ∈
          Ideal.span {Ideal.Quotient.mk _ (algebraMap (WittVector p O) (MvPowerSeries (Fin χ.n) (WittVector p O)) c)}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredParameters.boundaryColoring_of_parameterColoring (p : ℕ) [Fact p.Prime] (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredParameters.ParameterColoring.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.VanishingColumnsDivisible.{u} p := by
  intro Tr κ Er U x U0 χ M AA gv τ Tl g hx hoi O _ _ _ Vp χ' j' hU φ0 j Jg hL ψ hψl hψm m hxm a hva
  have hxπ : x ∈ ((U.T2.level κ.L').2.π.support : Set (U.T2.level κ.L').2.V) := hL.2.2.2.1
  have hgood := (U.T2.level κ.L').2.crs.2.2.2.2.2.2.2.2.2.2 x hxπ
  obtain ⟨k, z, σ, hcd, hmem⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredParameters.exists_coloredParameters_of_vanishing _ _ x hgood m hxm a hva
  obtain ⟨c, hcu, hc⟩ := hP Tr κ Er U x U0 χ M AA gv τ Tl g hx hoi O Vp χ' j' hU φ0 j Jg hL ψ hψl hψm m hxm k z σ hcd
  refine ⟨c, hcu, ?_⟩
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hmem
  rw [map_mul]
  exact Ideal.mul_mem_left _ _ hc

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredParameters.BoundaryColoring
