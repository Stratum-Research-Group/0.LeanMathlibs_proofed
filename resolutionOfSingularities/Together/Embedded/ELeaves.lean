import Mathlib
import Desingularization.Statements
import Together.Embedded.Statement
import Together.Embedded.StatementFive

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Together.Embedded

open Desingularization

def EmbeddedSetting (M : Scheme.{u}) (E X Z : Closeds M) : Prop :=
  QEF M ∧ IsRegular M ∧ IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal E) ∧
    (Z : Set M) ⊆ X ∧ (X : Set M) ⊆ closure ((X : Set M) \ (Z : Set M)) ∧
    ∀ x ∈ (X : Set M), x ∉ (Z : Set M) → GoodAt E X x

def complOpens {Y : Scheme.{u}} (C : Closeds Y) : Y.Opens :=
  ⟨(C : Set Y)ᶜ, C.2.isOpen_compl⟩

def strictTransformCloseds {M W : Scheme.{u}} (π : W ⟶ M) (X Z : Closeds M) : Closeds W :=
  ⟨closure (π.base ⁻¹' ((X : Set M) \ (Z : Set M))), isClosed_closure⟩

noncomputable abbrev reducedSubscheme {M : Scheme.{u}} (X : Closeds M) : Scheme.{u} :=
  (Scheme.IdealSheafData.vanishingIdeal X).subscheme

noncomputable abbrev reducedSubschemeι {M : Scheme.{u}} (X : Closeds M) : reducedSubscheme X ⟶ M :=
  (Scheme.IdealSheafData.vanishingIdeal X).subschemeι

def HasMinorsProperty {M : Scheme.{u}} (X : Closeds M) (Φ : M.IdealSheafData) : Prop :=
  ∀ x ∈ (X : Set M), ∀ (B : Type u) [CommRing B] [IsDomain B] [IsLocalRing B]
    [Algebra (M.presheaf.stalk x) B], IsLocalHom (algebraMap (M.presheaf.stalk x) B) →
    (∀ a ∈ idealAt (Scheme.IdealSheafData.vanishingIdeal X) x, algebraMap (M.presheaf.stalk x) B a = 0) →
    ∀ μ' : B, μ' ≠ 0 →
      Ideal.map (algebraMap (M.presheaf.stalk x) B) (idealAt Φ x) = Ideal.span {μ'} →
      ∃ (c d : ℕ) (y : Fin c → idealAt (Scheme.IdealSheafData.vanishingIdeal X) x)
        (g : Fin d → idealAt (Scheme.IdealSheafData.vanishingIdeal X) x)
        (P : Ideal (M.presheaf.stalk x))
        (hP : P ∈ (idealAt (Scheme.IdealSheafData.vanishingIdeal X) x).minimalPrimes)
        (μ : M.presheaf.stalk x) (b : Fin d → Fin c → B),
        Ideal.span (Set.range (fun j => (y j : M.presheaf.stalk x)) ∪
            Set.range (fun i => (g i : M.presheaf.stalk x))) =
          idealAt (Scheme.IdealSheafData.vanishingIdeal X) x ∧
        (∀ a ∈ P, algebraMap (M.presheaf.stalk x) B a = 0) ∧
        (haveI := hP.1.1; (c : WithBot ℕ∞) = ringKrullDim (Localization.AtPrime P)) ∧
        Ideal.map (algebraMap (M.presheaf.stalk x) B) (idealAt Φ x) ≤
          Ideal.span {algebraMap (M.presheaf.stalk x) B μ} ∧
        ∀ i, algebraMap (M.presheaf.stalk x) B μ •
          ((1 : B) ⊗ₜ[M.presheaf.stalk x] g i + ∑ j, b i j • ((1 : B) ⊗ₜ[M.presheaf.stalk x] y j)) = 0

def MinorsIdealExists : Prop :=
  ∀ (M : Scheme.{u}) (E X Z : Closeds M), EmbeddedSetting M E X Z →
    ∃ Φ : M.IdealSheafData, Scheme.IdealSheafData.vanishingIdeal X ≤ Φ ∧ (Φ.support : Set M) ⊆ Z ∧
      HasMinorsProperty X Φ

def XSideMonomialAt {M Y : Scheme.{u}} (E Z : Closeds M) (Φ : M.IdealSheafData) (φ : Y ⟶ M) (w : Y) :
    Prop :=
  ∃ (e : ℕ) (x : Fin e → Y.presheaf.stalk w) (a : Fin e → ℕ) (h : ℕ),
    IsRegularSystemOfParameters (Y.presheaf.stalk w) e x ∧
    idealAt ((Scheme.IdealSheafData.vanishingIdeal Z).comap φ) w = Ideal.span {∏ j, x j ^ a j} ∧
    idealAt ((Scheme.IdealSheafData.vanishingIdeal Z).comap φ) w ^ h ≤ idealAt (Φ.comap φ) w ∧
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

def IsXSideData {M : Scheme.{u}} (E X Z : Closeds M) (Φ Θ : M.IdealSheafData) {X₁ Y : Scheme.{u}}
    (ρ₁ : X₁ ⟶ reducedSubscheme X) (J₁ : X₁.IdealSheafData) (ρ₂ : Y ⟶ X₁) : Prop :=
  Scheme.IdealSheafData.vanishingIdeal X ≤ Θ ∧ (Θ.support : Set M) ⊆ Z ∧
    IsBlowup ρ₁ (Φ.comap (reducedSubschemeι X) * Θ.comap (reducedSubschemeι X) *
      (Scheme.IdealSheafData.vanishingIdeal Z).comap (reducedSubschemeι X)) ∧
    IsBlowup ρ₂ J₁ ∧ (J₁.support : Set X₁) ⊆ (ρ₁ ≫ reducedSubschemeι X).base ⁻¹' (Z : Set M) ∧
    IsRegular Y ∧
    IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal
      (preimageCloseds (ρ₂ ≫ ρ₁ ≫ reducedSubschemeι X) (Z ⊔ E))) ∧
    IsIso ((ρ₂ ≫ ρ₁) ∣_ complOpens (preimageCloseds (reducedSubschemeι X) Z)) ∧
    (∀ w : Y, IsInvertibleAt ((Scheme.IdealSheafData.vanishingIdeal Z).comap
      (ρ₂ ≫ ρ₁ ≫ reducedSubschemeι X)) w) ∧
    (∀ w : Y, IsInvertibleAt (Φ.comap (ρ₂ ≫ ρ₁ ≫ reducedSubschemeι X)) w) ∧
    ∀ w : Y, (ρ₂ ≫ ρ₁ ≫ reducedSubschemeι X).base w ∈ (Z : Set M) →
      XSideMonomialAt E Z Φ (ρ₂ ≫ ρ₁ ≫ reducedSubschemeι X) w

def XSideResolutionExists : Prop :=
  StrictLogResolutionTheorem.{u} → BlowupExistenceTheorem.{u} → BlowupChartsTheorem.{u} →
    BlowupProperTheorem.{u} →
    ∀ (M : Scheme.{u}) (E X Z : Closeds M), EmbeddedSetting M E X Z →
      ∀ Φ : M.IdealSheafData, Scheme.IdealSheafData.vanishingIdeal X ≤ Φ → (Φ.support : Set M) ⊆ Z →
        ∃ (Θ : M.IdealSheafData) (X₁ Y : Scheme.{u}) (ρ₁ : X₁ ⟶ reducedSubscheme X)
          (J₁ : X₁.IdealSheafData) (ρ₂ : Y ⟶ X₁), IsXSideData E X Z Φ Θ ρ₁ J₁ ρ₂

def DilatationReadyAt {M M₂ : Scheme.{u}} (E X Z : Closeds M) (π : M₂ ⟶ M) (k h : ℕ) (w : M₂) : Prop :=
  ∃ s : M₂.presheaf.stalk w, s ∈ nonZeroDivisors (M₂.presheaf.stalk w) ∧
    idealAt ((Scheme.IdealSheafData.vanishingIdeal Z).comap π) w = Ideal.span {s} ∧
    s ∉ idealAt (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds π X Z)) w ∧
    ∃ hp : (idealAt (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds π X Z)) w).IsPrime,
      idealAt ((Scheme.IdealSheafData.vanishingIdeal X).comap π) w ≤
        idealAt (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds π X Z)) w ∧
      Ideal.span {s ^ k} * idealAt (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds π X Z)) w ≤
        idealAt ((Scheme.IdealSheafData.vanishingIdeal X).comap π) w ∧
      ∃ (c d : ℕ) (y : Fin c → M₂.presheaf.stalk w) (t : Fin d → M₂.presheaf.stalk w),
        idealAt ((Scheme.IdealSheafData.vanishingIdeal X).comap π) w = Ideal.span (Set.range y ∪ Set.range t) ∧
        (∀ i, s ^ h * t i ∈
          idealAt (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds π X Z)) w *
            idealAt ((Scheme.IdealSheafData.vanishingIdeal X).comap π) w) ∧
        (haveI := hp;
          IsRegularLocalRing (Localization.AtPrime
              (idealAt (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds π X Z)) w)) ∧
            (c : WithBot ℕ∞) = ringKrullDim (Localization.AtPrime
              (idealAt (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds π X Z)) w))) ∧
        (haveI := hp; haveI : IsLocalRing (M₂.presheaf.stalk w ⧸
              idealAt (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds π X Z)) w) :=
            .of_surjective' _ Ideal.Quotient.mk_surjective;
          ∃ (e : ℕ) (x : Fin e → M₂.presheaf.stalk w) (a : Fin e → ℕ) (u : M₂.presheaf.stalk w),
            IsRegularSystemOfParameters (M₂.presheaf.stalk w ⧸
                idealAt (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds π X Z)) w) e
              (fun j => Ideal.Quotient.mk _ (x j)) ∧
            IsUnit (Ideal.Quotient.mk
              (idealAt (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds π X Z)) w) u) ∧
            Ideal.Quotient.mk (idealAt (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds π X Z)) w) s =
              Ideal.Quotient.mk _ (u * ∏ j, x j ^ a j) ∧
            ∃ (U : M.affineOpens) (hy : π.base w ∈ U.1) (n : ℕ) (f : Fin n → Γ(M, U.1)) (S : Finset (Fin n))
              (b : Fin n → Fin e → ℕ) (ι : Fin n → Option (Fin e)),
              IsRegularSystemOfParameters (M.presheaf.stalk (π.base w)) n
                (fun l => M.presheaf.germ U.1 (π.base w) hy (f l)) ∧
              (Scheme.IdealSheafData.vanishingIdeal E).ideal U = Ideal.span {∏ l ∈ S, f l} ∧
              (∀ l ∈ S, ∃ v : M₂.presheaf.stalk w, IsUnit v ∧
                Ideal.Quotient.mk (idealAt (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds π X Z)) w)
                    ((π.stalkMap w).hom (M.presheaf.germ U.1 (π.base w) hy (f l))) =
                  Ideal.Quotient.mk _ (v * (∏ j, x j ^ b l j) * (ι l).elim 1 x)) ∧
              (∀ l ∈ S, b l ≤ h • a) ∧
              (∀ l ∈ S, ∀ j, ι l = some j → a j = 0) ∧
              ∀ l ∈ S, ∀ l' ∈ S, ∀ j, ι l = some j → ι l' = some j → l = l')

def UniformDilatationBounds : Prop :=
  ∀ (M : Scheme.{u}) (E X Z : Closeds M) (M₂ : Scheme.{u}) (π : M₂ ⟶ M), CompactSpace M₂ →
    (∀ w ∈ (strictTransformCloseds π X Z : Set M₂), π.base w ∈ (Z : Set M) →
      ∃ V : M₂.Opens, w ∈ V ∧ ∃ k h : ℕ, ∀ w' ∈ V, w' ∈ (strictTransformCloseds π X Z : Set M₂) →
        π.base w' ∈ (Z : Set M) → DilatationReadyAt E X Z π k h w') →
    ∃ K H : ℕ, ∀ w ∈ (strictTransformCloseds π X Z : Set M₂), π.base w ∈ (Z : Set M) →
      DilatationReadyAt E X Z π K H w

def DilatationBlowupGood : Prop :=
  StrictLogResolutionTheorem.{u} → BlowupExistenceTheorem.{u} → BlowupChartsTheorem.{u} →
    BlowupProperTheorem.{u} →
    ∀ (M : Scheme.{u}) (E X Z : Closeds M), EmbeddedSetting M E X Z →
      ∀ (M₂ : Scheme.{u}) (π : M₂ ⟶ M), IsLocallyNoetherian M₂ → IsIso (π ∣_ complOpens Z) →
        IsEffectiveCartier ((Scheme.IdealSheafData.vanishingIdeal Z).comap π) →
        ∀ K H : ℕ, (∀ w ∈ (strictTransformCloseds π X Z : Set M₂), π.base w ∈ (Z : Set M) →
          DilatationReadyAt E X Z π K H w) →
        ∀ (M₃ : Scheme.{u}) (p₃ : M₃ ⟶ M₂),
          IsBlowup p₃ ((Scheme.IdealSheafData.vanishingIdeal X).comap π ⊔
            ((Scheme.IdealSheafData.vanishingIdeal Z).comap π) ^ (K + H + 2)) →
          (((Scheme.IdealSheafData.vanishingIdeal X).comap π ⊔
              ((Scheme.IdealSheafData.vanishingIdeal Z).comap π) ^ (K + H + 2)).support : Set M₂) ⊆
              π.base ⁻¹' (Z : Set M) ∧
            IsIso ((p₃ ≫ π) ∣_ complOpens Z) ∧
            IsEffectiveCartier ((Scheme.IdealSheafData.vanishingIdeal Z).comap (p₃ ≫ π)) ∧
            ∀ z ∈ (strictTransformCloseds (p₃ ≫ π) X Z : Set M₃),
              GoodAt (preimageCloseds (p₃ ≫ π) (Z ⊔ E)) (strictTransformCloseds (p₃ ≫ π) X Z) z

def IsLiftedXSide {M : Scheme.{u}} (X Z : Closeds M) {Y : Scheme.{u}} (ρ : Y ⟶ reducedSubscheme X)
    {M₁ M₂ : Scheme.{u}} (a₁ : M.IdealSheafData) (p₁ : M₁ ⟶ M) (a₂ : M₁.IdealSheafData) (p₂ : M₂ ⟶ M₁)
    (j : Y ⟶ M₂) : Prop :=
  IsBlowup p₁ a₁ ∧ IsBlowup p₂ a₂ ∧ IsLocallyNoetherian M₂ ∧ CompactSpace M₂ ∧
    IsIso ((p₂ ≫ p₁) ∣_ complOpens Z) ∧
    IsEffectiveCartier ((Scheme.IdealSheafData.vanishingIdeal Z).comap (p₂ ≫ p₁)) ∧
    IsClosedImmersion j ∧ j ≫ p₂ ≫ p₁ = ρ ≫ reducedSubschemeι X ∧
    Set.range j.base = (strictTransformCloseds (p₂ ≫ p₁) X Z : Set M₂)

def LiftToMExists : Prop :=
  StrictLogResolutionTheorem.{u} → BlowupExistenceTheorem.{u} → BlowupChartsTheorem.{u} →
    BlowupProperTheorem.{u} →
    ∀ (M : Scheme.{u}) (E X Z : Closeds M), EmbeddedSetting M E X Z →
      ∀ Φ : M.IdealSheafData, Scheme.IdealSheafData.vanishingIdeal X ≤ Φ → (Φ.support : Set M) ⊆ Z →
      ∀ (Θ : M.IdealSheafData) (X₁ Y : Scheme.{u}) (ρ₁ : X₁ ⟶ reducedSubscheme X) (J₁ : X₁.IdealSheafData)
        (ρ₂ : Y ⟶ X₁), IsXSideData E X Z Φ Θ ρ₁ J₁ ρ₂ →
        ∃ (M₁ M₂ : Scheme.{u}) (a₁ : M.IdealSheafData) (p₁ : M₁ ⟶ M) (a₂ : M₁.IdealSheafData) (p₂ : M₂ ⟶ M₁)
          (j : Y ⟶ M₂), IsLiftedXSide X Z (ρ₂ ≫ ρ₁) a₁ p₁ a₂ p₂ j ∧
          (a₁.support : Set M) ⊆ Z ∧ (a₂.support : Set M₁) ⊆ p₁.base ⁻¹' (Z : Set M)

def DilatationReadyNearStrictTransform : Prop :=
  ∀ (M : Scheme.{u}) (E X Z : Closeds M), EmbeddedSetting M E X Z →
    ∀ Φ : M.IdealSheafData, Scheme.IdealSheafData.vanishingIdeal X ≤ Φ → (Φ.support : Set M) ⊆ Z →
      HasMinorsProperty X Φ →
    ∀ (Θ : M.IdealSheafData) (X₁ Y : Scheme.{u}) (ρ₁ : X₁ ⟶ reducedSubscheme X) (J₁ : X₁.IdealSheafData)
      (ρ₂ : Y ⟶ X₁), IsXSideData E X Z Φ Θ ρ₁ J₁ ρ₂ →
    ∀ (M₁ M₂ : Scheme.{u}) (a₁ : M.IdealSheafData) (p₁ : M₁ ⟶ M) (a₂ : M₁.IdealSheafData) (p₂ : M₂ ⟶ M₁)
      (j : Y ⟶ M₂), IsLiftedXSide X Z (ρ₂ ≫ ρ₁) a₁ p₁ a₂ p₂ j →
    ∀ w ∈ (strictTransformCloseds (p₂ ≫ p₁) X Z : Set M₂), (p₂ ≫ p₁).base w ∈ (Z : Set M) →
      ∃ V : M₂.Opens, w ∈ V ∧ ∃ k h : ℕ, ∀ w' ∈ V, w' ∈ (strictTransformCloseds (p₂ ≫ p₁) X Z : Set M₂) →
        (p₂ ≫ p₁).base w' ∈ (Z : Set M) → DilatationReadyAt E X Z (p₂ ≫ p₁) k h w'

def IsThirdStage {M M₁ M₂ M₃ : Scheme.{u}} (E X Z : Closeds M) (a₁ : M.IdealSheafData) (p₁ : M₁ ⟶ M)
    (a₂ : M₁.IdealSheafData) (p₂ : M₂ ⟶ M₁) (a₃ : M₂.IdealSheafData) (p₃ : M₃ ⟶ M₂) : Prop :=
  IsBlowup p₁ a₁ ∧ IsBlowup p₂ a₂ ∧ IsBlowup p₃ a₃ ∧
    (a₁.support : Set M) ⊆ Z ∧ (a₂.support : Set M₁) ⊆ p₁.base ⁻¹' (Z : Set M) ∧
    (a₃.support : Set M₂) ⊆ (p₂ ≫ p₁).base ⁻¹' (Z : Set M) ∧
    IsIso ((p₃ ≫ p₂ ≫ p₁) ∣_ complOpens Z) ∧
    IsEffectiveCartier ((Scheme.IdealSheafData.vanishingIdeal Z).comap (p₃ ≫ p₂ ≫ p₁)) ∧
    ∀ z ∈ (strictTransformCloseds (p₃ ≫ p₂ ≫ p₁) X Z : Set M₃),
      GoodAt (preimageCloseds (p₃ ≫ p₂ ≫ p₁) (Z ⊔ E)) (strictTransformCloseds (p₃ ≫ p₂ ≫ p₁) X Z) z

def SecondStrictCallWithDivision : Prop :=
  StrictLogResolutionTheorem.{u} → BlowupExistenceTheorem.{u} → BlowupChartsTheorem.{u} →
    BlowupProperTheorem.{u} →
    ∀ (M : Scheme.{u}) (E X Z : Closeds M), EmbeddedSetting M E X Z →
    ∀ (M₁ M₂ M₃ : Scheme.{u}) (a₁ : M.IdealSheafData) (p₁ : M₁ ⟶ M) (a₂ : M₁.IdealSheafData) (p₂ : M₂ ⟶ M₁)
      (a₃ : M₂.IdealSheafData) (p₃ : M₃ ⟶ M₂), IsThirdStage E X Z a₁ p₁ a₂ p₂ a₃ p₃ →
      ∃ (W : Scheme.{u}) (p₄ : W ⟶ M₃) (J₄ J₄' : M₃.IdealSheafData),
        IsStrictLogResolution (preimageCloseds (p₃ ≫ p₂ ≫ p₁) (Z ⊔ E)) J₄ p₄ ∧ IsBlowup p₄ J₄' ∧
        (J₄'.support : Set M₃) ⊆ (p₃ ≫ p₂ ≫ p₁).base ⁻¹' (Z : Set M) ∧
        ∀ z ∈ (strictTransformCloseds (p₃ ≫ p₂ ≫ p₁) X Z : Set M₃),
          IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal
            (preimageCloseds (p₃ ≫ p₂ ≫ p₁) (Z ⊔ E))) z

def EmbeddedAssemblyOfStages : Prop :=
  StrictLogResolutionTheorem.{u} → BlowupExistenceTheorem.{u} → BlowupChartsTheorem.{u} →
    BlowupProperTheorem.{u} →
    ∀ (M : Scheme.{u}) (E X Z : Closeds M), EmbeddedSetting M E X Z →
    ∀ (M₁ M₂ M₃ W : Scheme.{u}) (a₁ : M.IdealSheafData) (p₁ : M₁ ⟶ M) (a₂ : M₁.IdealSheafData) (p₂ : M₂ ⟶ M₁)
      (a₃ : M₂.IdealSheafData) (p₃ : M₃ ⟶ M₂) (p₄ : W ⟶ M₃) (J₄ J₄' : M₃.IdealSheafData),
      IsThirdStage E X Z a₁ p₁ a₂ p₂ a₃ p₃ →
      IsStrictLogResolution (preimageCloseds (p₃ ≫ p₂ ≫ p₁) (Z ⊔ E)) J₄ p₄ → IsBlowup p₄ J₄' →
      (J₄'.support : Set M₃) ⊆ (p₃ ≫ p₂ ≫ p₁).base ⁻¹' (Z : Set M) →
      IsEmbeddedResolution E X Z (p₄ ≫ p₃ ≫ p₂ ≫ p₁)

def BlowupSequenceOfFour : Prop :=
  ∀ (M : Scheme.{u}) (E X Z : Closeds M) (M₁ M₂ M₃ W : Scheme.{u}) (a₁ : M.IdealSheafData) (p₁ : M₁ ⟶ M)
    (a₂ : M₁.IdealSheafData) (p₂ : M₂ ⟶ M₁) (a₃ : M₂.IdealSheafData) (p₃ : M₃ ⟶ M₂) (a₄ : M₃.IdealSheafData)
    (p₄ : W ⟶ M₃),
    IsBlowup p₁ a₁ → IsBlowup p₂ a₂ → IsBlowup p₃ a₃ → IsBlowup p₄ a₄ →
    (a₁.support : Set M) ⊆ Z → (a₂.support : Set M₁) ⊆ p₁.base ⁻¹' (Z : Set M) →
    (a₃.support : Set M₂) ⊆ (p₂ ≫ p₁).base ⁻¹' (Z : Set M) →
    (a₄.support : Set M₃) ⊆ (p₃ ≫ p₂ ≫ p₁).base ⁻¹' (Z : Set M) →
    IsEmbeddedResolution E X Z (p₄ ≫ p₃ ≫ p₂ ≫ p₁) →
    ∃ s : BlowupSequence M, s.CentersOver (Z : Set M) ∧ IsEmbeddedResolution E X Z s.topMap

def ColonByInvertible : Prop :=
  ∀ (Y : Scheme.{u}) [IsLocallyNoetherian Y] (K L : Y.IdealSheafData), IsEffectiveCartier L → K ≤ L →
    ∃ C : Y.IdealSheafData, (∀ U : Y.affineOpens, C.ideal U = (K.ideal U).colon (L.ideal U)) ∧ L * C = K

def ConstantExponentAlongDivisor : Prop :=
  ∀ (Y : Scheme.{u}) [IsLocallyNoetherian Y] (C D : Closeds Y) (J : Y.IdealSheafData),
    IsIrreducible (D : Set Y) → ¬ (D : Set Y) ⊆ C →
    (∀ y ∈ (D : Set Y), y ∉ (C : Set Y) → IsRegularLocalRing (Y.presheaf.stalk y) ∧
      IsInvertibleAt (Scheme.IdealSheafData.vanishingIdeal D) y) →
    (∀ y : Y, y ∉ (C : Set Y) → IsInvertibleAt J y) →
    ∃ n : ℕ, ∀ y ∈ (D : Set Y), y ∉ (C : Set Y) → ∀ d g : Y.presheaf.stalk y,
      idealAt (Scheme.IdealSheafData.vanishingIdeal D) y = Ideal.span {d} → idealAt J y = Ideal.span {g} →
      d ^ n ∣ g ∧ ¬ d ^ (n + 1) ∣ g

def RegularQuotientIdealIsParameterPart : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] (I : Ideal R), I ≠ ⊤ →
    IsRegularLocalRing R → IsRegularLocalRing (R ⧸ I) →
    ∃ (c m : ℕ) (x : Fin (c + m) → R), IsRegularSystemOfParameters R (c + m) x ∧
      I = Ideal.span (Set.range (fun j : Fin c => x (Fin.castAdd m j)))

def EmbeddedResolutionSingularLocusPerfectField : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (M : Scheme.{u}) (p : M ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] [QuasiCompact p], IsRegular M →
    ∀ X : Closeds M, ∃ Z : Closeds M,
      (Z : Set M) = (reducedSubschemeι X).base '' singularLocus (reducedSubscheme X) ∧
      ∃ s : BlowupSequence M, s.CentersOver (Z : Set M) ∧ IsEmbeddedResolution ⊥ X Z s.topMap

def EmbeddedResolutionSingularLocusOfSequenceForm : Prop :=
  RegularQuotientIdealIsParameterPart.{u} → EmbeddedResolutionBySequenceTheorem.{u} →
    EmbeddedResolutionSingularLocusPerfectField.{u}

def GoodLocusIsOpen : Prop :=
  ∀ M : Scheme.{u}, QEF M → ∀ E X : Closeds M,
    ∃ V : M.Opens, (V : Set M) ∩ (X : Set M) = {x : M | GoodAt E X x}

def EmbeddedResolutionAssembly : Prop :=
  MinorsIdealExists.{u} → XSideResolutionExists.{u} → LiftToMExists.{u} →
    DilatationReadyNearStrictTransform.{u} → UniformDilatationBounds.{u} → DilatationBlowupGood.{u} →
    SecondStrictCallWithDivision.{u} → EmbeddedAssemblyOfStages.{u} → BlowupSequenceOfFour.{u} →
    EmbeddedResolutionBySequenceOfMain.{u}

end Together.Embedded
