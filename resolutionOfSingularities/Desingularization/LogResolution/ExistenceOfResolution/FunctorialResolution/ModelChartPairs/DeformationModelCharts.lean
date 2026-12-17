import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveEquivariance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LiftExistenceDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTauDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.DeformationModelCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.ExistsDeformationModelCharts (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (sB : ℕ) (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Bs.X.V),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed Bs X ρ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant Bs X ρ (𝟙 X.V) →
  ∀ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ), χ.IsStrictWithColours X L γ → IsOpenImmersion χ.c →
  ∀ (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Bs.X.V p) (LB : Fin sB → Finset (Fin χB.n)) (γB : Fin χB.n → ℕ), χB.IsStrictWithColours Bs.X LB γB →
    IsOpenImmersion χB.c →
  ∀ B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p χB.C 0 χ.C,
    (∃ f : (χB.S ⧸ Ideal.span {χB.C.equation p}) →+* (χ.S ⧸ Ideal.span {χ.C.equation p}),
      f.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp B.L.Φ ∧
      Spec.map (CommRingCat.ofHom f) ≫ χB.c = χ.c ≫ ρ) →
  ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)) →
  ∃ (K K' : Type u) (_ : Field K) (_ : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K) (_ : Field K') (_ : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K')
    (_ : FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K') (_ : Algebra K K') (_ : IsScalarTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K K')
    (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K 0) (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ 0 K') (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K')
    (O : Type u) (_ : CommRing O) (_ : CharP O p) (_ : PerfectRing O p) (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (_ : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)),
    F₀.p = p ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀ (some Bs.N) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsEquivariantNormalCrossingsOpen p F₀ X' V Vp Bs.N ∧
    ∃ (A : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K') (σ : χ.S →+* A) (AB : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K) (σB : χB.S →+* AB),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ V ∧ Function.Surjective σ ∧ RingHom.ker σ = Ideal.span {χ.C.equation p} ∧
      (∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((σ (∏ i, χ.C.coord i ^ χ.C.α i) : A) : K')}) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AB ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec AB ⊆ F₀.X ∧ Function.Surjective σB ∧ RingHom.ker σB = Ideal.span {χB.C.equation p} ∧
      (∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec AB, F₀.π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((σB (∏ i, χB.C.coord i ^ χB.C.α i) : AB) : K)}) ∧
      ∀ sB, ((σ (B.L.Φ sB) : A) : K') = algebraMap K K' ((σB sB : AB) : K)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.DeformationModelCharts
