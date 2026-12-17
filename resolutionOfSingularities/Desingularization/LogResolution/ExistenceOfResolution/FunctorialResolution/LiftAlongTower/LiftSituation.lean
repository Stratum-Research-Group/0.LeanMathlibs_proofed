import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.StratificationData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.TowerLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PinnedGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.StalkMatrices
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.TransverseParameterConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TrivSqZeroExt

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {n : ℕ} {S : Type u} [CommRing S]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom (Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)) (ρ : WittVector p O) :
    S →+* MvPowerSeries (Fin n) (WittVector p O) :=
  (MvPowerSeries.rescale (fun _ => ρ)).comp Jg

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient (Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)) (ρ : WittVector p O) (E : S) :=
  MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ E}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedHom (Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)) (ρ : WittVector p O) (E : S) :
    S ⧸ Ideal.span {E} →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg ρ E :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ)) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [RingHom.comp_apply, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _)),
      mul_zero])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedHom_mk (Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)) (ρ : WittVector p O) (E s : S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedHom Jg ρ E (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ s) := rfl

end

variable {p : ℕ} [Fact p.Prime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)) (ρ : WittVector p O) :
    Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg ρ (χ.C.equation p))) ⟶ V :=
  Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedHom Jg ρ (χ.C.equation p))) ≫ χ.c

end

section

variable {p : ℕ} [Fact p.Prime]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.IsLiftSituation (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) (x : (U.T2.level κ.L').2.V)
    (U0 : U.firstOpen.V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Er.EE p) (M : ℕ) (AA : Matrix (Fin M) (Fin χ.n) Γ(U.firstOpen.V, U0.1))
    (gv : Fin M → Γ(U.firstOpen.V, U0.1)) (τ : Γ(U.firstOpen.V, U0.1)) (Tl : χ.S) (g : Fin M → χ.S)
    (hx : (U.T2.toBase κ.L').base x ∈ U0.1) [IsOpenImmersion χ.c]
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart U.firstOpen.V p) (j' : χ'.S →+* WittVector p O) (hU : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j').base z ∈ U0.1)
    (φ0 : (U.T2.level κ.L').2.V.presheaf.stalk x →+* (WittVector p O ⧸ Ideal.span {j' (χ'.C.equation p)}))
    (j : χ.S →+* WittVector p O) (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)) : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerHypotheses Tr κ Er U ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (U.I2.comap (U.T2.toBase κ.L')) ∧
    x ∈ (U.Ifff.support : Set (U.T2.level κ.L').2.V) ∧ x ∈ ((U.T2.level κ.L').2.π.support : Set (U.T2.level κ.L').2.V) ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PinnedGenerators Er κ.N U.firstOpen U.firstOpenToBase ((U.T2.toBase κ.L').base x) U0 χ M AA gv τ Tl g ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx τ = (U.T2.level κ.L').2.V.presheaf.germ ⊤ x trivial (U.secondTowerToBase.appTop Er.boundaryFunction) ∧
    (∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.IsGermOfIdealSection (U.T2.level κ.L').2.V (Er.I.comap U.secondTowerToBase) x (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx (gv a))) ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j' ∧
    (∃ (χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Er.EE p) (j₁ : χ₁.S →+* WittVector p O), χ₁.IsStrictForRootedSetup Er ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁ ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage U.firstOpenToBase χ' j' χ₁ j₁) ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U0 χ' j' hU τ ≠ 0 ∧ ¬ IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U0 χ' j' hU τ) ∧
    IsLocalHom φ0 ∧ (∀ s, φ0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U0 χ' j' hU s) ∧
    (∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.IsGermOfIdealSection (U.T2.level κ.L').2.V (Er.I.comap U.secondTowerToBase) x a → φ0 a = 0) ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage U.firstOpenToBase χ' j' χ j ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ.C j Jg ∧
    Ideal.span {j' (χ'.C.equation p)} = Ideal.span {j (χ.C.equation p)}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.RescaledQuotientNormalLocal (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) (x : (U.T2.level κ.L').2.V)
    (U0 : U.firstOpen.V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Er.EE p) (M : ℕ) (AA : Matrix (Fin M) (Fin χ.n) Γ(U.firstOpen.V, U0.1))
    (gv : Fin M → Γ(U.firstOpen.V, U0.1)) (τ : Γ(U.firstOpen.V, U0.1)) (Tl : χ.S) (g : Fin M → χ.S)
    (hx : (U.T2.toBase κ.L').base x ∈ U0.1) (_ : IsOpenImmersion χ.c)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart U.firstOpen.V p) (j' : χ'.S →+* WittVector p O) (hU : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j').base z ∈ U0.1)
    (φ0 : (U.T2.level κ.L').2.V.presheaf.stalk x →+* (WittVector p O ⧸ Ideal.span {j' (χ'.C.equation p)}))
    (j : χ.S →+* WittVector p O) (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.IsLiftSituation Tr κ Er U x U0 χ M AA gv τ Tl g hx O Vp χ' j' hU φ0 j Jg →
      IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p)) ∧ IsIntegrallyClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p)) ∧
        IsLocalRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.CentreIdealsCartierAtMovedPoint (p : ℕ) [Fact p.Prime] : Prop :=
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
        l ≫ U.T1.toBase i ≫ U.e0 = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg (j Tl ^ κ.N) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((U.K1 i).comap l)) ∧
      (∀ i < κ.L', ∀ l : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ κ.N) (χ.C.equation p))) ⟶ (U.T2.level i).2.V,
        l ≫ U.T2.toBase i ≫ U.firstOpenToBase = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg (j Tl ^ κ.N) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((U.K2 i).comap l))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.VanishingColumnsDivisible (p : ℕ) [Fact p.Prime] : Prop :=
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
    ∀ m, x ∈ (U.T2.level κ.L').2.B m → ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.VanishesOnColour (U.T2.level κ.L').2.V (U.T2.level κ.L').2.B x m a →
      ∃ c : WittVector p O, ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {j (χ.C.equation p)}) c) ∧
        ψ a ∈ Ideal.span {Ideal.Quotient.mk _ (algebraMap (WittVector p O) (MvPowerSeries (Fin χ.n) (WittVector p O)) c)}

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
