import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.CompatibleModels
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue {X : Scheme.{u}} (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O}
    (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ X) (U : X.Opens) (hU : g ⁻¹ᵁ U = ⊤)
    (f : Γ(X, U)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ :=
  algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) ((Scheme.ΓSpecIso (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ}))).hom.hom
    (((Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ}))).presheaf.map (homOfLE hU.ge).op).hom
      ((g.app U).hom f)))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {k K : Type u} [CommRing k] [Field K]
    [Algebra k K] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc k K) (U : X.Opens) (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ U) (f : Γ(X, U)) : K :=
  M.φ (((Uc : Scheme.{u}).presheaf.germ (Uc.ι ⁻¹ᵁ U) (genericPoint Uc) hgen).hom ((Uc.ι.app U).hom f))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedPoint {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
    [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ X) : Prop :=
  (∀ (U : X.Opens), U ≤ Uc → ∀ (hU : g ⁻¹ᵁ U = ⊤) (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ U) (f : Γ(X, U)),
    ∃ h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen f ∈ P.R, P.η ⟨_, h⟩ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U hU f) ∧
  ∀ m ∈ P.R, ∃ (U : X.Opens) (_ : U ≤ Uc) (hU : g ⁻¹ᵁ U = ⊤) (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ U) (a b : Γ(X, U)),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U hU b ≠ 0 ∧ m * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen a

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedChart {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
    [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p) (j : χ.S →+* WittVector p O) : Prop :=
  ∃ h : Ideal.span {j (χ.C.equation p)} = Ideal.span {P.ξ},
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedPoint M P (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j)

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.ChartMovePreservesClopen (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (sB : ℕ) (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Bs.X.V) (UB : Bs.X.V.Opens),
    IsClopen (UB : Set Bs.X.V) →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
  ∀ (χ χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (j : χ.S →+* WittVector p O) (j' : χ'.S →+* WittVector p O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j' → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSmallBaseMove Vp Bs X ρ χ j χ' j' → (∃ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ ρ ⁻¹ᵁ UB) →
    ∃ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j').base z ∈ ρ ⁻¹ᵁ UB

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
