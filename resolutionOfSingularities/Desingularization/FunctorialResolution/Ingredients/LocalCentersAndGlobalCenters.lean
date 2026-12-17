import Desingularization.FunctorialResolution.Ingredients.FlatBaseChangeProperties
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution

variable {k : Type u} [Field k] {j : ℕ}

def LocalCenterChoice (R : FunctorialBlowupTower k j) : Type (u + 1) :=
  ∀ (V : Desingularization.Functorial.Variety k) (ξ : V.scheme), R.IsGenericSingularPoint V ξ → (R.localScheme V ξ).IdealSheafData

namespace LocalCenterChoice

variable {R : FunctorialBlowupTower k j} (J : LocalCenterChoice R)

def IsCanonical : Prop :=
  ∀ (V W : Desingularization.Functorial.Variety k) (a : SmoothMorphism W V) (w : W.scheme) (ξ : V.scheme) (ha : a.f w = ξ) (hw : R.IsGenericSingularPoint W w) (hξ : R.IsGenericSingularPoint V ξ),
    (J V ξ hξ).comap (R.localSchemeMapOfEq a w ξ ha) = J W w hw

def IsAdmissible : Prop := ∀ (V : Desingularization.Functorial.Variety k) (ξ : V.scheme) (h : R.IsGenericSingularPoint V ξ), R.IsResolvingLocalCenter V ξ (J V ξ h)

end LocalCenterChoice

noncomputable def globalCenter (R : FunctorialBlowupTower k j) (J : LocalCenterChoice R) (V : Desingularization.Functorial.Variety k) : ((R.T V).stage j).IdealSheafData :=
  ⨅ ξ : {ξ : V.scheme // R.IsGenericSingularPoint V ξ},
    Scheme.Hom.ker ((J V ξ.1 ξ.2).subschemeι ≫ pullback.fst ((R.T V).toBase j) (V.scheme.fromSpecStalk ξ.1))

def IsTowerExtension (R : FunctorialBlowupTower k j) (R' : FunctorialBlowupTower k (j + 1)) (c : ∀ V : Desingularization.Functorial.Variety k, ((R.T V).stage j).IdealSheafData) :
    Prop :=
  ∀ V : Desingularization.Functorial.Variety k, ∃ e : ∀ i, i ≤ j → ((R'.T V).stage i ≅ (R.T V).stage i),
    (∀ i (hi : i ≤ j), (e i hi).hom ≫ (R.T V).toBase i = (R'.T V).toBase i) ∧
    (∀ i (hi : i < j), (R'.T V).blowupMap i ≫ (e i hi.le).hom = (e (i + 1) hi).hom ≫ (R.T V).blowupMap i) ∧
    (∀ i (hi : i < j), (R'.T V).center i = ((R.T V).center i).comap (e i hi.le).hom) ∧
    (R'.T V).center j = (c V).comap (e j le_rfl).hom

namespace Ingredients

def ExistsCanonicalLocalCenters : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j),
    HasInvariantLocalCenters R → ∃ J : LocalCenterChoice R, J.IsCanonical ∧ J.IsAdmissible

def GlobalCenterRestrictsToLocal : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j)
    (J : LocalCenterChoice R), J.IsCanonical → J.IsAdmissible → ∀ (V : Desingularization.Functorial.Variety k) (ξ : V.scheme) (h : R.IsGenericSingularPoint V ξ),
      (globalCenter R J V).comap (pullback.fst ((R.T V).toBase j) (V.scheme.fromSpecStalk ξ)) = J V ξ h

def GlobalCenterSmoothCompatible : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j)
    (J : LocalCenterChoice R), J.IsCanonical → J.IsAdmissible → ∀ (V W : Desingularization.Functorial.Variety k) (a : SmoothMorphism W V), globalCenter R J W = (globalCenter R J V).comap (R.map a j)

def ExistsTowerExtension : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j)
    (J : LocalCenterChoice R), J.IsCanonical → J.IsAdmissible → ∃ R' : FunctorialBlowupTower k (j + 1), IsTowerExtension R R' (globalCenter R J)

def ExtendedTowerSingularLocusDrops : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j)
    (J : LocalCenterChoice R) (R' : FunctorialBlowupTower k (j + 1)), J.IsCanonical → J.IsAdmissible → IsTowerExtension R R' (globalCenter R J) →
    ∀ V : Desingularization.Functorial.Variety k, R'.singularImage V ⊆ R.singularImage V ∧ ∀ ξ : V.scheme, R.IsGenericSingularPoint V ξ → ξ ∉ R'.singularImage V

def SingularLocusClosed : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j)
    (V : Desingularization.Functorial.Variety k), IsClosed (R.singularImage V)

def ExistsInitialTowerRule : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p], Nonempty (FunctorialBlowupTower k 0)

def DescendingChainDimensionBound : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] [QuasiSober X] [T0Space X] (S : ℕ → Set X),
    (∀ j, IsClosed (S j)) → interior (S 0) = ∅ →
    (∀ j, S (j + 1) ⊆ S j ∧ ∀ ξ ∈ S j, (∀ x ∈ S j, x ⤳ ξ → x = ξ) → ξ ∉ S (j + 1)) →
    ∀ j : ℕ, topologicalKrullDim X ≤ (j : WithBot ℕ∞) → S j = ∅

def FunctorialResolutionOfSteps : Prop :=
  ExistsCanonicalLocalCenters.{u} → GlobalCenterRestrictsToLocal.{u} → GlobalCenterSmoothCompatible.{u} → ExistsTowerExtension.{u} → ExtendedTowerSingularLocusDrops.{u} → SingularLocusClosed.{u} → ExistsInitialTowerRule.{u} →
    DescendingChainDimensionBound.{u} → FunctorialResolutionOfInvariantLocalCenters.{u}

end Ingredients

end Desingularization.FunctorialResolution
