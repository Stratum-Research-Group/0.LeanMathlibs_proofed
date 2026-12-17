import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.NormBoundConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.AffineWholeSpace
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
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.PointwiseNormConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.ballPointMorphism {n : ℕ} (Φ : MvPowerSeries (Fin n) (WittVector p O))
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) :
    Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ψ Φ})) ⟶
      Spec (CommRingCat.of (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ})) :=
  Spec.map (CommRingCat.ofHom (Ideal.quotientMap (Ideal.span {ψ Φ}) ψ.toRingHom
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl)))))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.constantPointMorphism {n : ℕ} (Φ : MvPowerSeries (Fin n) (WittVector p O)) :
    Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {MvPowerSeries.constantCoeff Φ})) ⟶
      Spec (CommRingCat.of (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ})) :=
  Spec.map (CommRingCat.ofHom (Ideal.quotientMap (Ideal.span {MvPowerSeries.constantCoeff Φ})
    (MvPowerSeries.constantCoeff (R := WittVector p O))
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl)))))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.MemPulledIdealAtPoint (η : WittVector p O) {Y : Scheme.{u}} (q : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {η})) ⟶ Y)
    (K : Y.IdealSheafData) (a : WittVector p O) : Prop :=
  (Scheme.ΓSpecIso (CommRingCat.of (WittVector p O ⧸ Ideal.span {η}))).inv (Ideal.Quotient.mk _ a) ∈
    (K.comap q).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.topAffineOpen _)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.PointwiseNormBound (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} (Φ : MvPowerSeries (Fin n) (WittVector p O)) {Y : Scheme.{u}}
    (l : Spec (CommRingCat.of (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ})) ⟶ Y)
    (K : Y.IdealSheafData) : Prop :=
  ∀ (ε : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ → ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.MemPulledIdealAtPoint (ψ Φ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.ballPointMorphism Φ ψ ≫ l) K a →
      ∃ b, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.MemPulledIdealAtPoint (MvPowerSeries.constantCoeff Φ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.constantPointMorphism Φ ≫ l) K b ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ Φ) a ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (MvPowerSeries.constantCoeff Φ) b

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.PointwiseNormBoundOnTower (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) (x : (U.T2.level κ.L').2.V)
    (U0 : U.firstOpen.V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Er.EE p) (M : ℕ) (AA : Matrix (Fin M) (Fin χ.n) Γ(U.firstOpen.V, U0.1))
    (gv : Fin M → Γ(U.firstOpen.V, U0.1)) (τ : Γ(U.firstOpen.V, U0.1)) (Tl : χ.S) (g : Fin M → χ.S)
    (hx : (U.T2.toBase κ.L').base x ∈ U0.1) (_ : IsOpenImmersion χ.c)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart U.firstOpen.V p) (j' : χ'.S →+* WittVector p O) (hU : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j').base z ∈ U0.1)
    (φ0 : (U.T2.level κ.L').2.V.presheaf.stalk x →+* (WittVector p O ⧸ Ideal.span {j' (χ'.C.equation p)}))
    (j : χ.S →+* WittVector p O) (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.IsLiftSituation Tr κ Er U x U0 χ M AA gv τ Tl g hx O Vp χ' j' hU φ0 j Jg →
      (∀ i < κ.L, ∀ l : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p))) ⟶ (U.T1.level i).2.V,
        l ≫ U.T1.toBase i ≫ U.e0 = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg (j Tl ^ κ.N) →
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.PointwiseNormBound Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ κ.N) (χ.C.equation p)) l (U.K1 i)) ∧
      (∀ i < κ.L', ∀ l : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p))) ⟶ (U.T2.level i).2.V,
        l ≫ U.T2.toBase i ≫ U.firstOpenToBase = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg (j Tl ^ κ.N) →
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.PointwiseNormBound Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ κ.N) (χ.C.equation p)) l (U.K2 i))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.PointwiseNormConditions
