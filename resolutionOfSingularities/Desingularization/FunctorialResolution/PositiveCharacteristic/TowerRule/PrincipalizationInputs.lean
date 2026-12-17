import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncPrincipalizationOverPerfectFields
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k]

structure _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput (k : Type u) [Field k] (s : ℕ) where
  variety : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety k
  boundary : Fin s → Set variety.X
  ideal : variety.X.IdealSheafData
  admissible : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput boundary ideal

structure _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom {s : ℕ} (W V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) where
  morphism : W.variety.X ⟶ V.variety.X
  smooth : Smooth morphism
  comp_structureMorphism : morphism ≫ V.variety.s = W.variety.s
  boundary_eq_preimage : ∀ n, W.boundary n = morphism ⁻¹' V.boundary n
  ideal_eq_comap : W.ideal = V.ideal.comap morphism

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.boundarySupport {s : ℕ} (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : Set V.variety.X := ⋃ n, V.boundary n

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex (s i m : ℕ) : ℕ := s + Nat.pair i m

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor {s : ℕ} (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (n : ℕ) : Set V.variety.X := if h : n < s then V.boundary ⟨n, h⟩ else ∅

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet {X Y : Scheme.{u}} (π : Y ⟶ X) (C Z : Set X) : Set Y := closure (π ⁻¹' Z \ π ⁻¹' C)

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal {s : ℕ} (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower V.variety.X) (i : ℕ) : (T.Y i).IdealSheafData :=
  V.ideal.comap (T.p i)

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerNonNormalCrossingsLocus {s : ℕ} (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower V.variety.X) (i : ℕ) : Set (T.Y i) :=
  {y | ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt (T.Y i) (T.B i) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal V T i) y}

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus {s : ℕ} (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : Set V.variety.X := {x | ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt V.variety.X V.boundary V.ideal x}

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IsAdmissibleTower {s : ℕ} (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower V.variety.X) (j : ℕ) : Prop :=
  ∃ G : V.variety.X.Opens, (G : Set V.variety.X) = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.boundarySupport V)ᶜ ∧
    (∀ n, T.B 0 n = T.p 0 ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor V n) ∧
    ∀ i : ℕ,
      (((T.c i).support : Set (T.Y i)) ⊆ T.p i ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus V) ∧
      IsNowhereDense ((T.c i).support : Set (T.Y i)) ∧ (j ≤ i → T.c i = ⊤) ∧
      IsProper (T.p i) ∧ IsReduced (T.Y i) ∧ Dense ((T.p i ⁻¹ᵁ G : (T.Y i).Opens) : Set (T.Y i)) ∧
      IsIso (T.p i ∣_ G) ∧
      (∀ n, IsClosed (T.B i n)) ∧ {n | (T.B i n).Nonempty}.Finite ∧
      (∀ n, (∀ m, n ≠ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s i m) → T.B (i + 1) n = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet (T.π i) ((T.c i).support) (T.B i n)) ∧
      (⋃ m, T.B (i + 1) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s i m)) = T.π i ⁻¹' ((T.c i).support : Set (T.Y i))

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IsTowerPullback {X W : Scheme.{u}} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower X) (T' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower W) (f : W ⟶ X) : Prop :=
  ∃ g : ∀ i, T'.Y i ⟶ T.Y i,
    ∀ i, IsPullback (g i) (T'.p i) (T.p i) f ∧
      (∀ h : T'.Y i ⟶ T.Y i, h ≫ T.p i = T'.p i ≫ f → h = g i) ∧
      T'.π i ≫ g i = g (i + 1) ≫ T.π i ∧
      T'.c i = (T.c i).comap (g i) ∧
      ∀ n, T'.B i n = g i ⁻¹' T.B i n

structure _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule (k : Type u) [Field k] (s j : ℕ) where
  tower : ∀ V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower V.variety.X
  tower_admissible : ∀ V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IsAdmissibleTower V (tower V) j
  tower_pullback : ∀ (V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V), _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IsTowerPullback (tower V) (tower W) a.morphism
  nonNormalCrossingsLocus_subset_image_center : ∀ V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s, 0 < j → _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus V ⊆ (tower V).p 0 '' ((tower V).c 0).support

section

variable {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.stageMap {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (i : ℕ) : (R.tower W).Y i ⟶ (R.tower V).Y i :=
  Classical.choose (R.tower_pullback V W a) i

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.unresolvedLocus (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : Set V.variety.X := (R.tower V).p j '' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerNonNormalCrossingsLocus V (R.tower V) j

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.IsGenericUnresolvedPoint (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) : Prop :=
  ξ ∈ R.unresolvedLocus V ∧ ∀ x ∈ R.unresolvedLocus V, x ⤳ ξ → x = ξ

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.localStage (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) : Scheme.{u} :=
  pullback ((R.tower V).p j) (V.variety.X.fromSpecStalk ξ)

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.localStageToSpecStalk (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) : R.localStage V ξ ⟶ Spec (V.variety.X.presheaf.stalk ξ) :=
  pullback.snd _ _

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.localStageToStage (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) : R.localStage V ξ ⟶ (R.tower V).Y j :=
  pullback.fst _ _

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.localStageMap {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) : R.localStage W w ⟶ R.localStage V (a.morphism w) :=
  pullback.map _ _ _ _ (R.stageMap a j) (Spec.map (a.morphism.stalkMap w)) a.morphism
    ((Classical.choose_spec (R.tower_pullback V W a) j).1.w).symm
    (Scheme.SpecMap_stalkMap_fromSpecStalk a.morphism).symm

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.localStageMapOfEq {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) (ξ : V.variety.X) (h : a.morphism w = ξ) :
    R.localStage W w ⟶ R.localStage V ξ :=
  match ξ, h with
  | _, rfl => R.localStageMap a w

structure _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.LocalBlowupDatum (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) where
  center : (R.localStage V ξ).IdealSheafData
  blowupScheme : Scheme.{u}
  proj : blowupScheme ⟶ R.localStage V ξ
  isBlowup : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong proj center
  exceptional : ℕ → Set blowupScheme

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.localColors {V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {ξ : V.variety.X} (D : R.LocalBlowupDatum V ξ) : ℕ ⊕ ℕ → Set D.blowupScheme :=
  Sum.elim (fun n => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet D.proj (D.center.support : Set (R.localStage V ξ)) (R.localStageToStage V ξ ⁻¹' (R.tower V).B j n)) D.exceptional

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.IsGoodLocalBlowup {V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {ξ : V.variety.X} (D : R.LocalBlowupDatum V ξ) : Prop :=
  ((D.center.support : Set (R.localStage V ξ)) = R.localStageToSpecStalk V ξ ⁻¹' {IsLocalRing.closedPoint (V.variety.X.presheaf.stalk ξ)}) ∧
    (∀ m, IsClosed (D.exceptional m)) ∧ {m | (D.exceptional m).Nonempty}.Finite ∧
    (⋃ m, D.exceptional m) = D.proj ⁻¹' (D.center.support : Set (R.localStage V ξ)) ∧
    ∀ b : D.blowupScheme, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt D.blowupScheme (R.localColors D) (V.ideal.comap (D.proj ≫ R.localStageToStage V ξ ≫ (R.tower V).p j)) b

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.IsInvariantLocalBlowup {V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {ξ : V.variety.X} (D : R.LocalBlowupDatum V ξ) : Prop :=
  ∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (y : Y.variety.X), R.IsGenericUnresolvedPoint Y y → ∀ (a b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y V) (ha : a.morphism y = ξ) (hb : b.morphism y = ξ),
    D.center.comap (R.localStageMapOfEq a y ξ ha) = D.center.comap (R.localStageMapOfEq b y ξ hb) ∧
    ∀ (W : Scheme.{u}) (g : W ⟶ R.localStage Y y)
      (hga : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (D.center.comap (g ≫ R.localStageMapOfEq a y ξ ha)))
      (hgb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (D.center.comap (g ≫ R.localStageMapOfEq b y ξ hb))) (m : ℕ),
      (⇑(Classical.choose (D.isBlowup.2 W _ hga).exists : W ⟶ D.blowupScheme)) ⁻¹' D.exceptional m =
        (⇑(Classical.choose (D.isBlowup.2 W _ hgb).exists : W ⟶ D.blowupScheme)) ⁻¹' D.exceptional m

end

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.HasCanonicalLocalBlowups {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) : Prop :=
  ∀ (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X), R.IsGenericUnresolvedPoint V ξ →
    ∃ (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) (_ : a.morphism w = ξ) (D : R.LocalBlowupDatum W w),
      R.IsGoodLocalBlowup D ∧ R.IsInvariantLocalBlowup D

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalLocalBlowupsExist : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j),
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.HasCanonicalLocalBlowups R

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.FunctorialPrincipalizationOfLocalBlowups : Prop := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalLocalBlowupsExist.{u} → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExistsFunctorialPrincipalizationWithNormalCrossings.{u}

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
