import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart.Domain {V : Scheme.{u}} {p : ℕ} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) : Scheme.{u} :=
  Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Scheme.{u}) (s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (π : V.IdealSheafData) {ι : Type}
    (B : ι → Set V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p s π B →
  ∀ (U : V.Opens) (z : V), z ∈ U → z ∈ (π.support : Set V) →
  ∃ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (L : ι → Finset (Fin χ.n)),
    IsOpenImmersion χ.c ∧ z ∈ Set.range χ.c.base ∧ Set.range χ.c.base ⊆ (U : Set V) ∧
    IsDomain (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) ∧ IsDomain (χ.S ⧸ Ideal.span {χ.C.equation p}) ∧
    (∃ f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* χ.S, f.FiniteType) ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _) ∧
    (∀ n, L n ⊆ χ.C.xs ∧
      χ.c ⁻¹' B n = ⋃ l ∈ L n, χ.Domain.zeroLocus (U := ⊤)
        {(Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv (Ideal.Quotient.mk _ (χ.C.coord l))}) ∧
    ∀ (Tm : V.IdealSheafData) (r0 : ℕ), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor Tm → (∀ U' : V.affineOpens, Tm.ideal U' ^ r0 = π.ideal U') →
      ∃ γ : Fin χ.n → ℕ, (∀ i, χ.C.α i = r0 * γ i) ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (Tm.comap χ.c) =
          (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ γ i)} : Set _)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartOverAtPoint {p : ℕ} [Fact p.Prime] {s : ℕ} (X X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (f : X'.V ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p)
    (L : Fin s → Finset (Fin χ.n)) (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X'.V p) (L' : Fin s → Finset (Fin χ'.n)) (w' : χ'.Domain) (w : χ.Domain) :
    Prop :=
  ∃ (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ.C χ'.C) (φq : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (χ'.S ⧸ Ideal.span {χ'.C.equation p}))
    (φb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* (χ'.S ⧸ Ideal.span {((p : ℕ) : χ'.S)})),
    φq.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ ∧
    φb.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ ∧
    χ'.c ≫ f = Spec.map (CommRingCat.ofHom φq) ≫ χ.c ∧
    (Spec.map (CommRingCat.ofHom φq)).base w' = w ∧
    Smooth (Spec.map (CommRingCat.ofHom φb)) ∧
    ∀ m, (Spec.map (CommRingCat.ofHom φb)).base ⁻¹' (⋃ l ∈ L m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ.C l) = ⋃ l ∈ L' m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ'.C l

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsCommonChartOverAtPoint (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (X₁ X₂ X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (f₁ : X'.V ⟶ X₁.V) (f₂ : X'.V ⟶ X₂.V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X₁ X' f₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X₂ X' f₂ →
  ∀ (χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X₁.V p) (L₁ : Fin s → Finset (Fin χ₁.n)) (γ₁ : Fin χ₁.n → ℕ), χ₁.IsStrictWithColours X₁ L₁ γ₁ →
  ∀ (χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X₂.V p) (L₂ : Fin s → Finset (Fin χ₂.n)) (γ₂ : Fin χ₂.n → ℕ), χ₂.IsStrictWithColours X₂ L₂ γ₂ →
  ∀ (z' : X'.V), z' ∈ (X'.π.support : Set X'.V) →
  ∀ (w₁ : χ₁.Domain) (w₂ : χ₂.Domain), χ₁.c.base w₁ = f₁.base z' → χ₂.c.base w₂ = f₂.base z' →
  ∃ (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X'.V p) (L' : Fin s → Finset (Fin χ'.n)) (γ' : Fin χ'.n → ℕ) (w' : χ'.Domain),
    χ'.IsStrictWithColours X' L' γ' ∧ χ'.c.base w' = z' ∧
    (IsOpenImmersion χ₁.c → IsOpenImmersion χ₂.c → IsOpenImmersion χ'.c) ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartOverAtPoint X₁ X' f₁ χ₁ L₁ χ' L' w' w₁ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartOverAtPoint X₂ X' f₂ χ₂ L₂ χ' L' w' w₂

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
