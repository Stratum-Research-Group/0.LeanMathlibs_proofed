import Mathlib
import Desingularization.Statements
import Desingularization.HironakaResolution.Blowup.StrictTransform
import Together.Embedded.ELeaves
import Together.Embedded.Principalization
import Together.Embedded.PLeaves.FirstBlowup
import Together.Embedded.FinalCall

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Together.Embedded.XSide

open Desingularization Together.Embedded

def ChartAt {M Y : Scheme.{u}} (E Z : Closeds M) (φ : Y ⟶ M) (w : Y) : Prop :=
  ∃ (e : ℕ) (x : Fin e → Y.presheaf.stalk w) (a : Fin e → ℕ) (h : ℕ),
    IsRegularSystemOfParameters (Y.presheaf.stalk w) e x ∧
    idealAt ((Scheme.IdealSheafData.vanishingIdeal Z).comap φ) w = Ideal.span {∏ j, x j ^ a j} ∧
    ∃ (U : M.affineOpens) (hy : φ.base w ∈ U.1) (n : ℕ) (f : Fin n → Γ(M, U.1)) (S : Finset (Fin n))
      (b : Fin n → Fin e → ℕ) (ι : Fin n → Option (Fin e)),
      IsRegularSystemOfParameters (M.presheaf.stalk (φ.base w)) n
        (fun l => M.presheaf.germ U.1 (φ.base w) hy (f l)) ∧
      (Scheme.IdealSheafData.vanishingIdeal E).ideal U = Ideal.span {∏ l ∈ S, f l} ∧
      (∀ l ∈ S, ∃ v : Y.presheaf.stalk w, IsUnit v ∧
        (φ.stalkMap w).hom (M.presheaf.germ U.1 (φ.base w) hy (f l)) =
          v * (∏ j, x j ^ b l j) * (ι l).elim 1 x) ∧
      (∀ l ∈ S, b l ≤ h • a) ∧
      (∀ l ∈ S, ∀ j, ι l = some j → a j = 0) ∧
      ∀ l ∈ S, ∀ l' ∈ S, ∀ j, ι l = some j → ι l' = some j → l = l'

def SettingFacts : Prop :=
  ∀ (M : Scheme.{u}) (E X Z : Closeds M), EmbeddedSetting M E X Z →
    QEF (reducedSubscheme X) ∧ IsReduced (reducedSubscheme X) ∧
    interior (preimageCloseds (reducedSubschemeι X) Z : Set (reducedSubscheme X)) = ∅ ∧
    interior (preimageCloseds (reducedSubschemeι X) E : Set (reducedSubscheme X)) = ∅ ∧
    ∀ x : reducedSubscheme X, (reducedSubschemeι X).base x ∉ (Z : Set M) →
      IsRegularLocalRing ((reducedSubscheme X).presheaf.stalk x) ∧
      IsStrictNormalCrossingsAt
        (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds (reducedSubschemeι X) E)) x

def DividesOffZ {M : Scheme.{u}} (E X Z : Closeds M) (Θ : (reducedSubscheme X).IdealSheafData) : Prop :=
  ∀ (Ψ : (reducedSubscheme X).IdealSheafData) (T : Scheme.{u}) (g : T ⟶ reducedSubscheme X),
    (Ψ.support : Set (reducedSubscheme X)) ⊆ preimageCloseds (reducedSubschemeι X) Z →
    IsBlowup g (Ψ * Θ * (Scheme.IdealSheafData.vanishingIdeal Z).comap (reducedSubschemeι X)) →
    ∀ K : T.IdealSheafData,
      (K.support : Set T) ⊆ (g ≫ reducedSubschemeι X).base ⁻¹' ((Z : Set M) ∪ E) →
      (∀ t : T, (g ≫ reducedSubschemeι X).base t ∉ (Z : Set M) → IsInvertibleAt K t) →
      ∃ L : T.IdealSheafData, IsEffectiveCartier L ∧
        ∀ U : T.affineOpens, Disjoint (U.1 : Set T) ((g ≫ reducedSubschemeι X).base ⁻¹' (Z : Set M)) →
          K.ideal U = L.ideal U

def ChartsOverZ {M : Scheme.{u}} (E X Z : Closeds M) (Θ : (reducedSubscheme X).IdealSheafData) : Prop :=
  ∀ (Ψ : (reducedSubscheme X).IdealSheafData) (T : Scheme.{u}) (g : T ⟶ reducedSubscheme X),
    (Ψ.support : Set (reducedSubscheme X)) ⊆ preimageCloseds (reducedSubschemeι X) Z →
    IsBlowup g (Ψ * Θ * (Scheme.IdealSheafData.vanishingIdeal Z).comap (reducedSubschemeι X)) →
    ∀ (W : Scheme.{u}) (p : W ⟶ T), IsRegular W →
      IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal
        (preimageCloseds (p ≫ g ≫ reducedSubschemeι X) (Z ⊔ E))) →
      IsIso (p ∣_ complOpens (preimageCloseds (g ≫ reducedSubschemeι X) Z)) →
      ∀ w : W, (p ≫ g ≫ reducedSubschemeι X).base w ∈ (Z : Set M) →
        ChartAt E Z (p ≫ g ≫ reducedSubschemeι X) w

def FactorExists : Prop :=
  StrictLogResolutionTheorem.{u} → BlowupExistenceTheorem.{u} → BlowupChartsTheorem.{u} →
    BlowupProperTheorem.{u} →
    ∀ (M : Scheme.{u}) (E X Z : Closeds M), EmbeddedSetting M E X Z →
      ∃ Θ : (reducedSubscheme X).IdealSheafData,
        (Θ.support : Set (reducedSubscheme X)) ⊆ preimageCloseds (reducedSubschemeι X) Z ∧
        DividesOffZ E X Z Θ ∧ ChartsOverZ E X Z Θ

def EffectiveCartierFactor : Prop :=
  ∀ (Y : Scheme.{u}) (A B : Y.IdealSheafData), IsEffectiveCartier (A * B) →
    IsEffectiveCartier A ∧ IsEffectiveCartier B

def InvertibleAtOfEffectiveCartier : Prop :=
  ∀ (Y : Scheme.{u}) (A : Y.IdealSheafData), IsEffectiveCartier A → ∀ y : Y, IsInvertibleAt A y

def InvertibleOverIsoLocus : Prop :=
  ∀ (T W : Scheme.{u}) (p : W ⟶ T) (J : T.IdealSheafData), IsBlowup p J →
    ∀ V : T.Opens, IsIso (p ∣_ V) → ∀ t ∈ V, IsInvertibleAt J t

def PowerInPullback : Prop :=
  ∀ (M Y : Scheme.{u}) [IsLocallyNoetherian Y] (Z : Closeds M) (Φ : M.IdealSheafData) (φ : Y ⟶ M),
    (Φ.support : Set M) ⊆ Z → ∀ w : Y, ∃ h : ℕ,
      idealAt ((Scheme.IdealSheafData.vanishingIdeal Z).comap φ) w ^ h ≤ idealAt (Φ.comap φ) w

def FactorProps {M : Scheme.{u}} (E X Z : Closeds M) (Θ : (reducedSubscheme X).IdealSheafData) {r : ℕ}
    (D : Fin r → Closeds (reducedSubscheme X)) : Prop :=
  (Θ.support : Set (reducedSubscheme X)) ⊆ preimageCloseds (reducedSubschemeι X) Z ∧
  (∀ t, IsIrreducible (D t : Set (reducedSubscheme X)) ∧
    ¬ (D t : Set (reducedSubscheme X)) ⊆ preimageCloseds (reducedSubschemeι X) Z ∧
    (D t : Set (reducedSubscheme X)) ⊆ preimageCloseds (reducedSubschemeι X) E) ∧
  (∀ x : reducedSubscheme X, (reducedSubschemeι X).base x ∉ (Z : Set M) →
    ∃ (U : (reducedSubscheme X).affineOpens) (hx : x ∈ U.1) (n : ℕ) (f : Fin n → Γ(reducedSubscheme X, U.1))
      (S : Finset (Fin n)),
      IsRegularSystemOfParameters ((reducedSubscheme X).presheaf.stalk x) n
        (fun i => (reducedSubscheme X).presheaf.germ U.1 x hx (f i)) ∧
      (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds (reducedSubschemeι X) E)).ideal U =
        Ideal.span {∏ i ∈ S, f i} ∧
      (∀ i ∈ S, ∃ t, (Scheme.IdealSheafData.vanishingIdeal (D t)).ideal U = Ideal.span {f i}) ∧
      ∀ t, x ∈ (D t : Set (reducedSubscheme X)) →
        ∃ i ∈ S, (Scheme.IdealSheafData.vanishingIdeal (D t)).ideal U = Ideal.span {f i}) ∧
  (∀ (Ψ : (reducedSubscheme X).IdealSheafData) (T : Scheme.{u}) (g : T ⟶ reducedSubscheme X),
    (Ψ.support : Set (reducedSubscheme X)) ⊆ preimageCloseds (reducedSubschemeι X) Z →
    IsBlowup g (Ψ * Θ * (Scheme.IdealSheafData.vanishingIdeal Z).comap (reducedSubschemeι X)) →
    ∀ t, IsEffectiveCartier ((Scheme.IdealSheafData.vanishingIdeal (D t)).comap g)) ∧
  (∀ C ∈ irreducibleComponents (E : Set M), ∀ t t', t ≠ t' →
    (reducedSubschemeι X).base '' (D t : Set (reducedSubscheme X)) ⊆ C →
    (reducedSubschemeι X).base '' (D t' : Set (reducedSubscheme X)) ⊆ C →
    (D t : Set (reducedSubscheme X)) ∩ D t' ⊆ preimageCloseds (reducedSubschemeι X) Z ∧
    ∀ (Ψ : (reducedSubscheme X).IdealSheafData) (T : Scheme.{u}) (g : T ⟶ reducedSubscheme X),
      (Ψ.support : Set (reducedSubscheme X)) ⊆ preimageCloseds (reducedSubschemeι X) Z →
      IsBlowup g (Ψ * Θ * (Scheme.IdealSheafData.vanishingIdeal Z).comap (reducedSubschemeι X)) →
      IsEffectiveCartier ((Scheme.IdealSheafData.vanishingIdeal (D t) ⊔
        Scheme.IdealSheafData.vanishingIdeal (D t')).comap g))

def ComponentsExist : Prop :=
  StrictLogResolutionTheorem.{u} → BlowupExistenceTheorem.{u} → BlowupChartsTheorem.{u} →
    BlowupProperTheorem.{u} →
    ∀ (M : Scheme.{u}) (E X Z : Closeds M), EmbeddedSetting M E X Z →
      ∃ (Θ : (reducedSubscheme X).IdealSheafData) (r : ℕ) (D : Fin r → Closeds (reducedSubscheme X)),
        FactorProps E X Z Θ D

def DivisionOfFactor : Prop :=
  StrictLogResolutionTheorem.{u} → BlowupExistenceTheorem.{u} → BlowupChartsTheorem.{u} →
    BlowupProperTheorem.{u} →
    ∀ (M : Scheme.{u}) (E X Z : Closeds M), EmbeddedSetting M E X Z →
      ∀ (Θ : (reducedSubscheme X).IdealSheafData) (r : ℕ) (D : Fin r → Closeds (reducedSubscheme X)),
        FactorProps E X Z Θ D → DividesOffZ E X Z Θ

def ChartsOfFactor : Prop :=
  StrictLogResolutionTheorem.{u} → BlowupExistenceTheorem.{u} → BlowupChartsTheorem.{u} →
    BlowupProperTheorem.{u} →
    ∀ (M : Scheme.{u}) (E X Z : Closeds M), EmbeddedSetting M E X Z →
      ∀ (Θ : (reducedSubscheme X).IdealSheafData) (r : ℕ) (D : Fin r → Closeds (reducedSubscheme X)),
        FactorProps E X Z Θ D → ChartsOverZ E X Z Θ

end Together.Embedded.XSide
