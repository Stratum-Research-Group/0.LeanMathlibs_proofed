import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredParameters.BoundaryColoring
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredParameters.VanishingOnComponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisors.BoundaryFunctions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisors.ColoringsFromTeichmullerDivisors
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisors.DivisorsOfTeichmuller (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) (x : (U.T2.level κ.L').2.V)
    (U0 : U.firstOpen.V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Er.EE p) (M : ℕ) (AA : Matrix (Fin M) (Fin χ.n) Γ(U.firstOpen.V, U0.1))
    (gv : Fin M → Γ(U.firstOpen.V, U0.1)) (τ : Γ(U.firstOpen.V, U0.1)) (Tl : χ.S) (g : Fin M → χ.S)
    (hx : (U.T2.toBase κ.L').base x ∈ U0.1) (_ : IsOpenImmersion χ.c)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart U.firstOpen.V p) (j' : χ'.S →+* WittVector p O) (hU : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j').base z ∈ U0.1)
    (φ0 : (U.T2.level κ.L').2.V.presheaf.stalk x →+* (WittVector p O ⧸ Ideal.span {j' (χ'.C.equation p)}))
    (j : χ.S →+* WittVector p O) (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.IsLiftSituation Tr κ Er U x U0 χ M AA gv τ Tl g hx O Vp χ' j' hU φ0 j Jg →
    ∀ a : O, a ≠ 0 → ∀ d : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p), ¬ IsUnit d →
      d ∣ algebraMap (WittVector p O) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p)) (WittVector.teichmuller p a) →
      ∃ b : O, Vp.v b < 1 ∧
        d ∈ Ideal.span {algebraMap (WittVector p O) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p)) (WittVector.teichmuller p b)}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisors.parameterColoring_of_divisorsOfTeichmuller (p : ℕ) [Fact p.Prime] (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.TeichmullerUnitFactorization.{u} p) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisors.DivisorsOfTeichmuller.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredParameters.ParameterColoring.{u} p := by
  intro Tr κ Er U x U0 χ M AA gv τ Tl g hx hoi O _ _ _ Vp χ' j' hU φ0 j Jg hL ψ hψl hψm m hxm k z σ hcd
  obtain ⟨hmax, hdim, -, hcol⟩ := hcd
  have hL' := hL
  obtain ⟨⟨-, -, -, -, hRun⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCh, -⟩ := hL'
  have hreg : IsRegularLocalRing ((U.T2.level κ.L').2.V.presheaf.stalk x) := (U.T2.level κ.L').2.crs.2.2.2.2.1 x
  have hvan := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisors.vanishingOnComponent_boundaryFunction Tr κ Er U hRun x m
  have hmem := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredParameters.mem_span_of_vanishingOnComponent _ x hreg z hmax hdim (σ ⟨m, hxm⟩) m (fun x' h => hcol ⟨m, hxm⟩ x' h) _ hvan
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 hmem
  obtain ⟨a, w, ha, hw, hτ⟩ := hT Tr κ Er U x U0 χ M AA gv τ Tl g hx hoi O Vp χ' j' hU φ0 j Jg hL
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisors.powerSeriesImage_boundaryFunction_eq U x χ Jg _ ψ hψm, ← he, map_mul] at hτ
  have hdvd : ψ (z (σ ⟨m, hxm⟩)) ∣
      algebraMap (WittVector p O) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p)) (WittVector.teichmuller p a) :=
    ⟨ψ e * ↑hw.unit⁻¹, by rw [← mul_assoc, mul_comm (ψ (z _)), hτ, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
  have hzm : z (σ ⟨m, hxm⟩) ∈ maximalIdeal _ := hmax ▸ Ideal.subset_span ⟨_, rfl⟩
  have hnu : ¬ IsUnit (ψ (z (σ ⟨m, hxm⟩))) := fun hu => hzm ((isUnit_map_iff ψ _).1 hu)
  obtain ⟨b, hb, hbm⟩ := hD Tr κ Er U x U0 χ M AA gv τ Tl g hx hoi O Vp χ' j' hU φ0 j Jg hL a ha _ hnu hdvd
  exact ⟨WittVector.teichmuller p b, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisors.not_isUnit_teichmuller_of_lt_one Vp _ hCh.2 b hb, hbm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisors.boundaryColoring_of_divisorsOfTeichmuller (p : ℕ) [Fact p.Prime] (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.TeichmullerUnitFactorization.{u} p) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisors.DivisorsOfTeichmuller.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.VanishingColumnsDivisible.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredParameters.boundaryColoring_of_parameterColoring p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisors.parameterColoring_of_divisorsOfTeichmuller p hT hD)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisors.ColoringsFromTeichmullerDivisors
