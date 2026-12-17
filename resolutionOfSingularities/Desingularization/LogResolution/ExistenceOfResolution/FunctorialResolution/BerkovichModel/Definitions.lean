import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichExponentModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint.RootedSetupChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.Definitions
open AlgebraicGeometry CategoryTheory

universe u

section

section

variable {p : ℕ} [Fact p.Prime]

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.CoordinateIndex (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) : Type u := E.EE.IdealSheafData × ℕ

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.logCoordinates {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint E) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.CoordinateIndex E → ℝ :=
  fun x => Real.log (max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm P.valuation P.chart P.point x.1) ((P.boundaryNorm : ℝ) ^ x.2)) / Real.log (P.boundaryNorm : ℝ)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.realizedCoordinates (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.CoordinateIndex E → ℝ) :=
  Set.range (fun x : {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint E // P.IsAdmissible} => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.logCoordinates x.1)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.coordinateGraph (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {W : Scheme.{u}} (ρ : W ⟶ E.EE) (K : W.IdealSheafData) (M : ℕ) :
    Set ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.CoordinateIndex E → ℝ) × ℝ) :=
  {z | ∃ (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint E) (_ : P.IsAdmissible) (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p) (j' : χ'.S →+* WittVector p P.Coefficients),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint P.valuation χ' j' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ' j' P.chart P.point ∧
    z = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.logCoordinates P, Real.log (max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm P.valuation χ' j' K) ((P.boundaryNorm : ℝ) ^ M)) / Real.log (P.boundaryNorm : ℝ))}

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedCoordinatesClosed (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p, IsClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.realizedCoordinates E)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelGraphClosureFunctional (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (W : Scheme.{u}) (ρ : W ⟶ E.EE), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.IsProperModelMap E ρ → ∀ (K : W.IdealSheafData) (M : ℕ),
    1 ≤ M → ∀ z₁ ∈ closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.coordinateGraph E ρ K M), ∀ z₂ ∈ closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.coordinateGraph E ρ K M),
      z₁.1 = z₂.1 → z₁.2 = z₂.2

end

section

section

variable {p : ℕ} [Fact p.Prime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radiusIdeal (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) : E.EE.IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span {E.boundaryFunction})

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.axiomaticCoordinates (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.CoordinateIndex E → ℝ) :=
  (⋂ x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.CoordinateIndex E, {φ | φ x ∈ Set.Icc (0 : ℝ) x.2}) ∩
  (⋂ (J : E.EE.IdealSheafData) (M : ℕ) (M' : ℕ) (_ : M ≤ M'), {φ | φ (J, M) = min (φ (J, M')) M}) ∩
  (⋂ (J : E.EE.IdealSheafData) (J' : E.EE.IdealSheafData) (M : ℕ), {φ | φ (J ⊔ J', M) = min (φ (J, M)) (φ (J', M))}) ∩
  (⋂ (J : E.EE.IdealSheafData) (J' : E.EE.IdealSheafData) (M : ℕ),
    {φ | φ (J * J', M) = min (φ (J, M) + φ (J', M)) M}) ∩
  (⋂ M : ℕ, {φ | φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radiusIdeal E, M) = min 1 (M : ℝ)}) ∩
  (⋂ M : ℕ, {φ | φ (E.I, M) = M})

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinatesSatisfyAxioms (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint E), P.IsAdmissible → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.logCoordinates P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.axiomaticCoordinates E

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AxiomaticCoordinatesRealized (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p), ∀ φ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.axiomaticCoordinates E, ∃ (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint E) (_ : P.IsAdmissible), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.logCoordinates P = φ

end

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltIdealNormSup (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Scheme.{u}) (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j : χ.S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j → ∀ J J' : V.IdealSheafData,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (J ⊔ J') = max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J')

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltIdealNormMultiplicative (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Scheme.{u}) (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j : χ.S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j → ∀ J J' : V.IdealSheafData,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (J * J') = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J'

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltIdealNormPrincipal (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Scheme.{u}) (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j : χ.S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j → ∀ f : Γ(V, ⊤),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j f : ℝ)

end

section

section

variable {p : ℕ} [Fact p.Prime]

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.SchemeCoordinateIndex (W : Scheme.{u}) : Type u := W.IdealSheafData × ℕ

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeLogCoordinates {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint E) {W : Scheme.{u}} (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p)
    (j' : χ'.S →+* WittVector p P.Coefficients) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.SchemeCoordinateIndex W → ℝ :=
  fun x => Real.log (max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm P.valuation χ' j' x.1) ((P.boundaryNorm : ℝ) ^ x.2)) / Real.log (P.boundaryNorm : ℝ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates (W : Scheme.{u}) : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.SchemeCoordinateIndex W → ℝ) :=
  (⋂ x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.SchemeCoordinateIndex W, {φ | φ x ∈ Set.Icc (0 : ℝ) x.2}) ∩
  (⋂ (J : W.IdealSheafData) (M : ℕ) (M' : ℕ) (_ : M ≤ M'), {φ | φ (J, M) = min (φ (J, M')) M}) ∩
  (⋂ (J : W.IdealSheafData) (J' : W.IdealSheafData) (M : ℕ), {φ | φ (J ⊔ J', M) = min (φ (J, M)) (φ (J', M))}) ∩
  (⋂ (J : W.IdealSheafData) (J' : W.IdealSheafData) (M : ℕ),
    {φ | φ (J * J', M) = min (φ (J, M) + φ (J', M)) M})

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.compatibleCoordinates (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {W : Scheme.{u}} (ρ : W ⟶ E.EE) : Set ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.CoordinateIndex E → ℝ) × (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.SchemeCoordinateIndex W → ℝ)) :=
  {z | z.1 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.realizedCoordinates E ∧ z.2 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates W ∧ ∀ (J : E.EE.IdealSheafData) (M : ℕ), z.2 (J.comap ρ, M) = z.1 (J, M)}

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltIdealNormComap (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (W V : Scheme.{u}) (ρ : W ⟶ V) (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p) (j' : χ'.S →+* WittVector p O) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j' → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ' j' χ j → ∀ J : V.IdealSheafData,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j' (J.comap ρ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompatibleCoordinatesDetermined (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (W : Scheme.{u}) (ρ : W ⟶ E.EE), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.IsProperModelMap E ρ →
    ∀ z₁ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.compatibleCoordinates E ρ, ∀ z₂ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.compatibleCoordinates E ρ, z₁.1 = z₂.1 → z₁.2 = z₂.2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.Definitions
