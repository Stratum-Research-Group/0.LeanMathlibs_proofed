import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncPrincipalizationOverPerfectFields
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogLiftPullbackCondition
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : ℕ)
    (T : ∀ (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety k), (Fin s → Set V.X) → V.X.IdealSheafData → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower V.X) : Prop :=
  (∀ (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety k) (B : Fin s → Set V.X) (I : V.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput B I →
    ∃ G : V.X.Opens, (G : Set V.X) = (⋃ n, B n)ᶜ ∧
      ∀ i : ℕ,
        ((((T V B I).c i).support : Set ((T V B I).Y i)) ⊆ (T V B I).p i ⁻¹' (⋃ n, B n)) ∧
        (topologicalKrullDim V.X ≤ (i : WithBot ℕ∞) → (T V B I).c i = ⊤) ∧
        IsProper ((T V B I).p i) ∧ IsReduced ((T V B I).Y i) ∧
        Dense (((T V B I).p i ⁻¹ᵁ G : ((T V B I).Y i).Opens) : Set ((T V B I).Y i)) ∧
        IsIso ((T V B I).p i ∣_ G) ∧
        (∀ n, IsClosed ((T V B I).B i n)) ∧ {n | ((T V B I).B i n).Nonempty}.Finite ∧
        (topologicalKrullDim V.X ≤ (i : WithBot ℕ∞) →
          (∀ y : (T V B I).Y i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt ((T V B I).Y i) ((T V B I).B i) (I.comap ((T V B I).p i)) y) ∧
          (⋃ n, (T V B I).B i n) = (T V B I).p i ⁻¹' (⋃ n, B n))) ∧
  ∀ (V V' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety k) (f : V'.X ⟶ V.X), Smooth f → f ≫ V.s = V'.s →
    ∀ (B : Fin s → Set V.X) (I : V.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput B I →
    ∃ g : ∀ i, (T V' (fun n => f ⁻¹' B n) (I.comap f)).Y i ⟶ (T V B I).Y i,
      ∀ i, IsPullback (g i) ((T V' (fun n => f ⁻¹' B n) (I.comap f)).p i) ((T V B I).p i) f ∧
        (∀ h : (T V' (fun n => f ⁻¹' B n) (I.comap f)).Y i ⟶ (T V B I).Y i,
          h ≫ (T V B I).p i = (T V' (fun n => f ⁻¹' B n) (I.comap f)).p i ≫ f → h = g i) ∧
        (T V' (fun n => f ⁻¹' B n) (I.comap f)).π i ≫ g i = g (i + 1) ≫ (T V B I).π i ∧
        (T V' (fun n => f ⁻¹' B n) (I.comap f)).c i = ((T V B I).c i).comap (g i) ∧
        ∀ n, (T V' (fun n => f ⁻¹' B n) (I.comap f)).B i n = g i ⁻¹' (T V B I).B i n

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdeal {R : Type u} [CommRing R] (I : Ideal R) : Prop :=
  ∀ f : R, (∃ (n : ℕ) (c : ℕ → R), 0 < n ∧ (∀ i, c i ∈ I ^ i) ∧
    f ^ n + ∑ i ∈ Finset.range n, c (n - i) * f ^ i = 0) → f ∈ I

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf {X : Scheme.{u}} (I : X.IdealSheafData) : Prop := ∀ U : X.affineOpens, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdeal (I.ideal U)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen (R : Type u) [CommRing R] : (Spec (CommRingCat.of R)).affineOpens :=
  ⟨⊤, isAffineOpen_top _⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec {R : Type u} [CommRing R] (I : (Spec (CommRingCat.of R)).IdealSheafData) : Set R :=
  (fun x : Γ(Spec (CommRingCat.of R), (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R).1) => (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom x) ''
    (I.ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R) : Set Γ(Spec (CommRingCat.of R), (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R).1))

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {X : Scheme.{u}} (ρ : Spec (CommRingCat.of O) ⟶ X)
    (I : X.IdealSheafData) : ℝ :=
  sSup ((fun a : O => (V.v a : ℝ)) '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap ρ))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerCenterNorm (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {X : Scheme.{u}} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower X) (i : ℕ)
    (ρ : Spec (CommRingCat.of O) ⟶ X) : ℝ :=
  sSup {r | ∃ ρ' : Spec (CommRingCat.of O) ⟶ T.Y i, ρ' ≫ T.p i = ρ ∧ r = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt V ρ' (T.c i)}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.GenericPointMapsInto [IsDomain O] {X : Scheme.{u}} (ρ : Spec (CommRingCat.of O) ⟶ X) (G : Set X) : Prop :=
  ρ.base (genericPoint (Spec (CommRingCat.of O))) ∈ G

end

section
variable (p : ℕ) [Fact p.Prime]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncMorphism {V V' : Scheme.{u}} (π : V.IdealSheafData) (π' : V'.IdealSheafData) {ι : Type} (B : ι → Set V)
    (B' : ι → Set V') (f : V' ⟶ V) : Prop :=
  Smooth f ∧ π' = π.comap f ∧ ∀ n, B' n = f ⁻¹' B n

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart.IsStrict {V : Scheme.{u}} {p : ℕ} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (π : V.IdealSheafData) {ι : Type} (B : ι → Set V) :
    Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ.c) = (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _) ∧
  ∀ n, ∃ L : Finset (Fin χ.n), L ⊆ χ.C.xs ∧
    χ.c ⁻¹' B n = ⋃ l ∈ L, (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).zeroLocus (U := ⊤)
      {(Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv (Ideal.Quotient.mk _ (χ.C.coord l))}

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) : Prop :=
  (∃ τ₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp χ.C j τ₀) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (J : V.IdealSheafData) : ℝ :=
  sSup {r | ∃ s : χ.S, Ideal.Quotient.mk _ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (J.comap χ.c) ∧
    r = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) : ℝ)}

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerLiftUnique (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (T : ∀ (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)), (Fin s → Set V.X) → V.X.IdealSheafData → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower V.X),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T →
    ∀ (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)) (B : Fin s → Set V.X) (I : V.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput B I →
    ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] [IsDomain O] (_Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
      (ρ : Spec (CommRingCat.of O) ⟶ V.X), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.GenericPointMapsInto ρ (⋃ n, B n)ᶜ →
      ∀ i, ∃! ρ' : Spec (CommRingCat.of O) ⟶ (T V B I).Y i, ρ' ≫ (T V B I).p i = ρ

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.CenterNormSmoothPullback (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (T : ∀ (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)), (Fin s → Set V.X) → V.X.IdealSheafData → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower V.X),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T →
    ∀ (V V' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)) (f : V'.X ⟶ V.X), Smooth f → f ≫ V.s = V'.s →
    ∀ (B : Fin s → Set V.X) (I : V.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput B I →
    ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
      (ρ : Spec (CommRingCat.of O) ⟶ V'.X) (i : ℕ),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerCenterNorm Vp (T V' (fun n => f ⁻¹' B n) (I.comap f)) i ρ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerCenterNorm Vp (T V B I) i (ρ ≫ f)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.CenterNormEqOfSamePullback (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (T : ∀ (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)), (Fin s → Set V.X) → V.X.IdealSheafData → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower V.X),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T →
    ∀ (V R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)) (a b : R.X ⟶ V.X), Smooth a → Smooth b → a ≫ V.s = R.s → b ≫ V.s = R.s →
    ∀ (B : Fin s → Set V.X) (I : V.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput B I →
      (∀ n, a ⁻¹' B n = b ⁻¹' B n) → I.comap a = I.comap b →
    ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
      (ρ : Spec (CommRingCat.of O) ⟶ R.X) (i : ℕ),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerCenterNorm Vp (T V B I) i (ρ ≫ a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerCenterNorm Vp (T V B I) i (ρ ≫ b)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IntegrallyClosedIdealEqOfUntiltNormEq (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Scheme.{u}) (s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (π : V.IdealSheafData) {ι : Type}
    (B : ι → Set V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p s π B →
  ∀ (J J' : V.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf J → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf J' →
    (J.support : Set V) ⊆ π.support → (J'.support : Set V) ⊆ π.support →
    (∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
      ∀ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O), χ.IsStrict π B → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J') →
    J = J'

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart.asChartOfDomain {V : Scheme.{u}} {p : ℕ} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))) p :=
  ⟨χ.n, χ.S, χ.C, 𝟙 _, inferInstance⟩

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint {V : Scheme.{u}} (χ₁ χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j₁ : χ₁.S →+* WittVector p O) (j₂ : χ₂.S →+* WittVector p O) :
    Prop :=
  ∃ h : Ideal.span {j₁ (χ₁.C.equation p)} = Ideal.span {j₂ (χ₂.C.equation p)},
    Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap (Ideal.span {j₁ (χ₁.C.equation p)}) j₁
        ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl))))) ≫ χ₁.c =
    Spec.map (CommRingCat.ofHom (Ideal.quotientMap (Ideal.span {j₂ (χ₂.C.equation p)}) j₂
        ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl))))) ≫ χ₂.c

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltIdealNormChartIndependent (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Scheme.{u}) (J : V.IdealSheafData) (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (χ₁ χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j₁ : χ₁.S →+* WittVector p O) (j₂ : χ₂.S →+* WittVector p O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₂ j₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ₁ j₁ J = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ₂ j₂ J

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.GlueIntegrallyClosedIdealsOnCharts (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Scheme.{u}) (s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (π : V.IdealSheafData) {ι : Type}
    (B : ι → Set V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p s π B →
  ∀ (χ : {z // z ∈ (π.support : Set V)} → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (K : ∀ z, (Spec (CommRingCat.of ((χ z).S ⧸ Ideal.span {(χ z).C.equation p}))).IdealSheafData),
    (∀ z, (χ z).IsStrict π B ∧ IsOpenImmersion (χ z).c ∧ z.1 ∈ Set.range (χ z).c.base ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf (K z) ∧
      ((K z).support : Set (Spec (CommRingCat.of ((χ z).S ⧸ Ideal.span {(χ z).C.equation p})))) ⊆
        ((π.comap (χ z).c).support : Set (Spec (CommRingCat.of ((χ z).S ⧸ Ideal.span {(χ z).C.equation p}))))) →
    (∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
      ∀ z₁ z₂ (j₁ : (χ z₁).S →+* WittVector p O) (j₂ : (χ z₂).S →+* WittVector p O),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp (χ z₁) j₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp (χ z₂) j₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint (χ z₁) (χ z₂) j₁ j₂ →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp (χ z₁).asChartOfDomain j₁ (K z₁) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp (χ z₂).asChartOfDomain j₂ (K z₂)) →
    ∃ K' : V.IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf K' ∧ (K'.support : Set V) ⊆ π.support ∧
      ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
        ∀ z (j : (χ z).S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp (χ z) j →
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp (χ z) j K' = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp (χ z).asChartOfDomain j (K z)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointHasChartLift (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Scheme.{u}) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
  ∀ (ξ : WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ →
  ∀ η : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (WittVector p O ⧸ Ideal.span {ξ}),
    (∃ a : WittVector p O, Ideal.Quotient.mk _ a = η (Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i)) ∧
      0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ a ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ a < 1) →
    ∃ j : χ.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j ∧ Ideal.span {j (χ.C.equation p)} = Ideal.span {ξ} ∧
      ∀ s, Ideal.Quotient.mk (Ideal.span {ξ}) (j s) = η (Ideal.Quotient.mk _ s)

end

end Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
