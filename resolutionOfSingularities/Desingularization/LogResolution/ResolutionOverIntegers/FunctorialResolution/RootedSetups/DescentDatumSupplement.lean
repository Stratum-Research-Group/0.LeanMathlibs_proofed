import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.FlatOverBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMapAdd {p : ℕ} [Fact p.Prime] {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) :
    ∀ n j, (T.level (j + n)).2.V ⟶ (T.level j).2.V
  | 0, _ => 𝟙 _
  | n + 1, j => T.ν (j + n) ≫ towerMapAdd T n j

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap {p : ℕ} [Fact p.Prime] {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) (k j : ℕ) (h : j ≤ k) :
    (T.level k).2.V ⟶ (T.level j).2.V :=
  eqToHom (by rw [Nat.add_sub_cancel' h]) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMapAdd T (k - j) j

section
variable {X : Scheme.{u}}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsGradedCover (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) : Prop :=
  (∀ x : X, ∃ U ∈ g.St, x ∈ U.1) ∧
  (∀ U ∈ g.St, ∀ V ∈ g.St, ∀ x : X, x ∈ U.1 → x ∈ V.1 → ∃ W ∈ g.St, x ∈ W.1 ∧ W.1 ≤ U.1 ∧ W.1 ≤ V.1) ∧
  (∀ U ∈ g.St, DirectSum.IsInternal (g.wt U) ∧ SetLike.GradedMonoid (g.wt U)) ∧
  (∀ U ∈ g.St, ∀ V ∈ g.St, ∀ h : V.1 ≤ U.1, ∀ l, ∀ s ∈ g.wt U l, X.presheaf.map (homOfLE h).op s ∈ g.wt V l) ∧
  (∀ U ∈ g.St, ∀ l, ∀ s ∈ g.wt U l, X.affineBasicOpen s ∈ g.St)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant {Y : Scheme.{u}} (gX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (gY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Y) (f : Y ⟶ X) : Prop :=
  (∀ y : Y, ∃ U' ∈ gY.St, ∃ U ∈ gX.St, y ∈ U'.1 ∧ U'.1 ≤ f ⁻¹ᵁ U.1) ∧
  ∀ U ∈ gX.St, ∀ U' ∈ gY.St, ∀ h : U'.1 ≤ f ⁻¹ᵁ U.1, ∀ l, ∀ s ∈ gX.wt U l,
    Y.presheaf.map (homOfLE h).op (f.app U.1 s) ∈ gY.wt U' l

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsWeightIdeal (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (l : ℤ) (I : X.IdealSheafData) : Prop :=
  ∀ U ∈ g.St, I.ideal U = Ideal.span (g.wt U l : Set Γ(X, U.1))

end

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading {p : ℕ} [Fact p.Prime] {X : Scheme.{u}} (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ X) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Er.EE where
  St := {U' | ∃ U : X.affineOpens, U'.1 = q ⁻¹ᵁ U.1}
  wt U' l := AddSubgroup.closure {s | ∃ (U : X.affineOpens) (h : U'.1 = q ⁻¹ᵁ U.1) (g : Γ(X, U.1)) (a : ℕ) (b : ℤ),
    (a : ℤ) - (Er.r0 : ℤ) * b = l ∧
    s = Er.EE.presheaf.map (homOfLE h.le).op (q.app U.1 g) *
      Er.EE.presheaf.map (homOfLE le_top).op (Er.T' ^ a * ((Er.w_unit.unit ^ b : Γ(Er.EE, ⊤)ˣ) : Γ(Er.EE, ⊤)))}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.logMonoid {R : Type u} [CommRing R] (f : R) : Set R := {a | ∃ n : ℕ, a ∣ f ^ n}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.MonomialIndependent {R : Type u} [CommRing R] {n : ℕ} (m : Fin n → R) : Prop :=
  ∀ a b : Fin n → ℕ, Associated (∏ i, m i ^ a i) (∏ i, m i ^ b i) → a = b

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.logMonoidIdeal {R : Type u} [CommRing R] (f : R) : Ideal R := Ideal.span {a | a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.logMonoid f ∧ ¬ IsUnit a}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsLogRegularRing (R : Type u) [CommRing R] (f : R) : Prop :=
  IsDomain R ∧ IsIntegrallyClosed R ∧
  (∃ (r : ℕ) (m : Fin r → R), (∀ i, m i ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.logMonoid f) ∧
    ∀ a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.logMonoid f, ∃ (k : Fin r → ℕ) (v : Rˣ), a = v * ∏ i, m i ^ k i) ∧
  IsRegularLocalRing (R ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.logMonoidIdeal f) ∧
  ∃ (n : ℕ) (m : Fin n → R), (∀ i, m i ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.logMonoid f) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.MonomialIndependent m ∧
    (∀ m' : Fin (n + 1) → R, (∀ i, m' i ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.logMonoid f) → ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.MonomialIndependent m') ∧
    ringKrullDim R = ringKrullDim (R ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.logMonoidIdeal f) + (n : WithBot ℕ∞)

section
variable {p : ℕ} [Fact p.Prime] {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.centerIdealProduct (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) : D.U.Ifff.subscheme.IdealSheafData :=
  (∏ j : Fin κ.L, ((D.U.K1 j).comap
      (D.U.Ifff.subschemeι ≫ D.U.T2.toBase κ.L' ≫ D.U.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap D.U.T1 κ.L j j.2.le)) ^ (δ.E1 j)) *
  ∏ j : Fin κ.L', ((D.U.K2 j).comap (D.U.Ifff.subschemeι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap D.U.T2 κ.L' j j.2.le)) ^ (δ.E2 j)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.pushforwardProductIdeal (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) : D.Nu.IdealSheafData := (D.centerIdealProduct δ ^ δ.n1).map D.φ

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.weightIdealProduct (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) : D.U.Ifff.subscheme.IdealSheafData := ∏ l : Fin κ.r0, D.Il l

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.pushforwardWeightedIdeal (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) : D.Nu.IdealSheafData :=
  (((D.pushforwardProductIdeal δ).comap D.φ) ^ δ.eJ * D.weightIdealProduct).map D.φ

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.weightZeroIdeal (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) : E.EE.IdealSheafData :=
  ((D.pushforwardWeightedIdeal δ) ^ κ.r0).map (D.ν ≫ D.Er.I.subschemeι ≫ D.q)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.boundaryFunction (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) : Γ(D.Fb, ⊤) := (D.πb ≫ E.I.subschemeι).appTop E.T

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.outputIdealAlong (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (Mk : ℕ × ℕ) (R : ∀ V : Scheme.{u}, Γ(V, ⊤) → V.IdealSheafData)
    {B : Scheme.{u}} (π : B ⟶ D.Fb) : E.EE.IdealSheafData :=
  ((((D.weightZeroIdeal δ).comap (π ≫ D.πb ≫ E.I.subschemeι)) ^ Mk.1 * (R D.Fb D.boundaryFunction).comap π) ^ Mk.2).map
    (π ≫ D.πb ≫ E.I.subschemeι)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.outputIdeal (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (Mk : ℕ × ℕ) (R : ∀ V : Scheme.{u}, Γ(V, ⊤) → V.IdealSheafData) :
    E.EE.IdealSheafData := by
  classical exact
    if h : ∃ (B : Scheme.{u}) (π : B ⟶ D.Fb), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π (R D.Fb D.boundaryFunction) then
      D.outputIdealAlong δ Mk R (Classical.choose (Classical.choose_spec h))
    else ⊤

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum {p : ℕ} [Fact p.Prime] (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p)
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E D.Er D.q D.t ∧ κ.IsAdmissible ∧ D.Er.r0 = κ.r0 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupHasJetExponent D.Er κ.h ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTwoTowerConstructionViaJets Tr κ D.Er D.U ∧
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup D.ν ⊤ ∧ D.φ ≫ D.ν ≫ D.Er.I.subschemeι = D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase ∧
  D.gN.IsGradedCover ∧ D.gY.IsGradedCover ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading D.Er D.q) D.gN (D.ν ≫ D.Er.I.subschemeι) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant D.gN D.gY D.φ ∧
  (∀ l : ℕ, D.gY.IsWeightIdeal (l : ℤ) (D.Il l)) ∧
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup D.πb ((D.weightZeroIdeal δ).comap E.I.subschemeι)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsResolvingIdeal {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (J : E.EE.IdealSheafData) : Prop :=
  E.I ≤ J ∧ (J.support : Set E.EE) ⊆ E.EE.zeroLocus (U := ⊤) {E.T} ∧
    ∃ (B : Scheme.{u}) (π : B ⟶ E.I.subscheme), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π (J.comap E.I.subschemeι) ∧
      ∀ b : B, IsRegularLocalRing (B.presheaf.stalk b)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumExists (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr → ∀ (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleConstantsViaJets Tr κ E →
    ∀ δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents, ∃ D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E D

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.ResolvingIdealComapIff (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (f : E'.EE ⟶ E.EE) (J : E.EE.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E' → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom f →
    Surjective f → (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsResolvingIdeal E J ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsResolvingIdeal E' (J.comap f))

end

end Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
