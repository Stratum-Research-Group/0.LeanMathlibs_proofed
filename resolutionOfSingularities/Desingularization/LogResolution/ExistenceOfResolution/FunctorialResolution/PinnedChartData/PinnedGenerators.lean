import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PointHomPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.EqualityOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.StratificationOfTowerInvariants
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PinnedGenerators
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PinnedGenerators {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (N : ℕ) {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ E.EE) (x : X.V)
    (U : X.V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p) (M : ℕ)
    (AA : Matrix (Fin M) (Fin χ.n) Γ(X.V, U.1)) (gv : Fin M → Γ(X.V, U.1)) (τ : Γ(X.V, U.1)) (Tl : χ.S)
    (g : Fin M → χ.S) : Prop :=
    x ∈ U.1 ∧ χ.IsStrictForRootedSetup E ∧ χ.IsLiftOfSection E.boundaryFunction Tl ∧
    (∃ k ∈ χ.C.xs, ∃ (r : ℕ) (v : χ.S), IsUnit v ∧ Tl = χ.C.coord k ^ r * v) ∧
    (∀ a, Ideal.Quotient.mk _ (g a) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (E.I.comap χ.c)) ∧
    (∀ z : χ.S, Ideal.Quotient.mk _ z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (E.I.comap χ.c) → ∃ (b : Fin M → χ.S) (e : χ.S),
      z = ∑ a, b a * g a + e * χ.C.equation p) ∧
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
  ∀ (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (j' : χ'.S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j' →
    (∃ (χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p) (j₁ : χ₁.S →+* WittVector p O), χ₁.IsStrictForRootedSetup E ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ' j' χ₁ j₁) →
    ∀ hU : (∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j').base z ∈ U.1),
    ∃ (j : χ.S →+* WittVector p O) (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O))
      (rr ss : Fin M → WittVector p O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ' j' χ j ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow Vp χ j E.I E.boundaryFunction N ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ.C j Jg ∧
      (∀ a, j (g a) = j Tl ^ (N - 1) * rr a + ss a * j (χ.C.equation p)) ∧
      (∀ a i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ' j' hU (AA a i) = Ideal.Quotient.mk (Ideal.span {j' (χ'.C.equation p)}) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss a i)) ∧
      (∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ' j' hU (gv a) = Ideal.Quotient.mk (Ideal.span {j' (χ'.C.equation p)}) (j Tl ^ (N - 1) * rr a)) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ' j' hU τ = Ideal.Quotient.mk (Ideal.span {j' (χ'.C.equation p)}) (j Tl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.pinnedGenerators_restrict_boundaryFunction {p : ℕ} [Fact p.Prime] {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {N : ℕ} {s : ℕ} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ E.EE}
    {x : X.V} {U : X.V.affineOpens} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p} {M : ℕ} {AA : Matrix (Fin M) (Fin χ.n) Γ(X.V, U.1)}
    {gv : Fin M → Γ(X.V, U.1)} {τ : Γ(X.V, U.1)} {Tl : χ.S} {g : Fin M → χ.S}
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PinnedGenerators E N X ρ x U χ M AA gv τ Tl g) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PinnedGenerators E N X ρ x U χ M AA gv (X.V.presheaf.map (homOfLE le_top).op (ρ.appTop E.boundaryFunction)) Tl g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hD
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  intro O _ _ _ Vp hAC hF χ' j' hj' hex hU
  obtain ⟨j, Jg, rr, ss, c1, c2, c3, c4, c5, c6, c7, -⟩ := h7 O Vp hAC hF χ' j' hj' hex hU
  exact ⟨j, Jg, rr, ss, c1, c2, c3, c4, c5, c6, c7, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.pointHom_pullback ρ U χ' j' hU χ j c2 E.boundaryFunction Tl h3⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PinnedGenerators
