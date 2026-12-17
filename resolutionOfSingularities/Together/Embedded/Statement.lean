import Mathlib
import Desingularization.Statements

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Together.Embedded

open Desingularization

def QEF (X : Scheme.{u}) : Prop :=
  IsNoetherian X ∧ IsQuasiExcellent X ∧ ∀ x : X, HasFFiniteResidueFieldAt X x

def IsInvertibleAt {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) : Prop :=
  ∃ f ∈ nonZeroDivisors (X.presheaf.stalk x), idealAt I x = Ideal.span {f}

def IsLocallyMonomialAt {W : Scheme.{u}} (D K : W.IdealSheafData) (w : W) : Prop :=
  ∃ (U : W.affineOpens) (hw : w ∈ U.1) (n : ℕ) (f : Fin n → Γ(W, U.1)) (S : Finset (Fin n)) (a : Fin n → ℕ),
    IsRegularSystemOfParameters (W.presheaf.stalk w) n (fun i => W.presheaf.germ U.1 w hw (f i)) ∧
      (∀ i, i ∉ S → a i = 0) ∧
      D.ideal U = Ideal.span {∏ i ∈ S, f i} ∧
      K.ideal U = Ideal.span {∏ i, f i ^ a i}

def GoodAt {M : Scheme.{u}} (E X : TopologicalSpace.Closeds M) (x : M) : Prop :=
  ∃ (U : M.affineOpens) (hx : x ∈ U.1) (n : ℕ) (f : Fin n → Γ(M, U.1)) (S T : Finset (Fin n)),
    Disjoint S T ∧
      IsRegularSystemOfParameters (M.presheaf.stalk x) n (fun i => M.presheaf.germ U.1 x hx (f i)) ∧
      (Scheme.IdealSheafData.vanishingIdeal E).ideal U = Ideal.span {∏ i ∈ S, f i} ∧
      (Scheme.IdealSheafData.vanishingIdeal X).ideal U = Ideal.span (f '' (T : Set (Fin n)))

def preimageCloseds {X Y : Scheme.{u}} (π : Y ⟶ X) (B : TopologicalSpace.Closeds X) :
    TopologicalSpace.Closeds Y :=
  ⟨π.base ⁻¹' (B : Set X), IsClosed.preimage π.base.hom.continuous B.2⟩

def IsLocallyMonomialPrincipalization {X X₁ W : Scheme.{u}} (I : X.IdealSheafData)
    (E B : TopologicalSpace.Closeds X) (π₁ : X₁ ⟶ X) (J : X₁.IdealSheafData) (π₂ : W ⟶ X₁) : Prop :=
  IsBlowup π₁ I ∧ IsBlowup π₂ J ∧ (J.support : Set X₁) ⊆ π₁.base ⁻¹' (B : Set X) ∧
    IsProper (π₂ ≫ π₁) ∧ IsRegular W ∧
    IsEffectiveCartier (I.comap (π₂ ≫ π₁)) ∧
    IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds (π₂ ≫ π₁) B)) ∧
    (∀ w : W, IsLocallyMonomialAt (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds (π₂ ≫ π₁) B))
      (I.comap (π₂ ≫ π₁)) w) ∧
    ∀ U : X.Opens, (∀ x ∈ U, IsInvertibleAt I x ∧
        IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal (I.support ⊔ E)) x) →
      IsIso ((π₂ ≫ π₁) ∣_ U)

def LocallyMonomialPrincipalizationTheorem : Prop :=
  ∀ X : Scheme.{u}, QEF X → IsReduced X →
    ∀ (I : X.IdealSheafData) (E : TopologicalSpace.Closeds X),
      interior (I.support : Set X) = ∅ → interior (E : Set X) = ∅ →
      ∃ (B : TopologicalSpace.Closeds X) (X₁ W : Scheme.{u}) (π₁ : X₁ ⟶ X) (J : X₁.IdealSheafData)
        (π₂ : W ⟶ X₁),
        (B : Set X) = (I.support : Set X) ∪ (E : Set X) ∪ singularLocus X ∧
        IsLocallyMonomialPrincipalization I E B π₁ J π₂

def LocallyMonomialPrincipalizationPerfectField : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] [QuasiCompact p], IsReduced X →
    ∀ (I : X.IdealSheafData) (E : TopologicalSpace.Closeds X),
      interior (I.support : Set X) = ∅ → interior (E : Set X) = ∅ →
      ∃ (B : TopologicalSpace.Closeds X) (X₁ W : Scheme.{u}) (π₁ : X₁ ⟶ X) (J : X₁.IdealSheafData)
        (π₂ : W ⟶ X₁),
        (B : Set X) = (I.support : Set X) ∪ (E : Set X) ∪ singularLocus X ∧
        IsLocallyMonomialPrincipalization I E B π₁ J π₂

def IsEmbeddedResolution {M W : Scheme.{u}} (E X Z : TopologicalSpace.Closeds M) (π : W ⟶ M) : Prop :=
  IsProper π ∧ IsRegular W ∧
    IsIso (π ∣_ (⟨(Z : Set M)ᶜ, Z.2.isOpen_compl⟩ : M.Opens)) ∧
    IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds π (Z ⊔ E))) ∧
    IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds π Z)) ∧
    ∀ w ∈ closure (π.base ⁻¹' ((X : Set M) \ (Z : Set M))),
      GoodAt (preimageCloseds π (Z ⊔ E))
        ⟨closure (π.base ⁻¹' ((X : Set M) \ (Z : Set M))), isClosed_closure⟩ w

def LocallyMonomialPrincipalizationOfMain : Prop :=
  StrictLogResolutionTheorem.{u} → BlowupExistenceTheorem.{u} → BlowupChartsTheorem.{u} →
    BlowupProperTheorem.{u} → LocallyMonomialPrincipalizationTheorem.{u}

def LocallyMonomialPrincipalizationPerfectFieldOfGeneral : Prop :=
  LocallyMonomialPrincipalizationTheorem.{u} → LocallyMonomialPrincipalizationPerfectField.{u}

end Together.Embedded
