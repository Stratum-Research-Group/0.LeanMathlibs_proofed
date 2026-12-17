import Mathlib
import Desingularization.Statements
import Together.Embedded.Statement
import Together.Embedded.ELeaves

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Together.Embedded

open Desingularization

def CartierComapOfBlowupRegular : Prop :=
  ∀ (Y W : Scheme.{u}) [IsLocallyNoetherian Y] (D J : Y.IdealSheafData) (p : W ⟶ Y),
    IsEffectiveCartier D → IsBlowup p J → IsRegular W → IsEffectiveCartier (D.comap p)

def SncOfCartierInsideSnc : Prop :=
  ∀ (W : Scheme.{u}) [IsLocallyNoetherian W] (B : Closeds W) (K : W.IdealSheafData),
    IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal B) → IsEffectiveCartier K →
    (K.support : Set W) ⊆ B → IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal K.support)

def ThirdStageCallHypotheses : Prop :=
  StrictLogResolutionTheorem.{u} → BlowupExistenceTheorem.{u} → BlowupChartsTheorem.{u} →
    BlowupProperTheorem.{u} →
    ∀ (M : Scheme.{u}) (E X Z : Closeds M), EmbeddedSetting M E X Z →
    ∀ (M₁ M₂ M₃ : Scheme.{u}) (a₁ : M.IdealSheafData) (p₁ : M₁ ⟶ M) (a₂ : M₁.IdealSheafData) (p₂ : M₂ ⟶ M₁)
      (a₃ : M₂.IdealSheafData) (p₃ : M₃ ⟶ M₂), IsThirdStage E X Z a₁ p₁ a₂ p₂ a₃ p₃ →
      IsNoetherian M₃ ∧ IsQuasiExcellent M₃ ∧ IsReduced M₃ ∧
        singularLocus M₃ ⊆ (preimageCloseds (p₃ ≫ p₂ ≫ p₁) (Z ⊔ E) : Set M₃) ∧
        interior (preimageCloseds (p₃ ≫ p₂ ≫ p₁) (Z ⊔ E) : Set M₃) = ∅ ∧
        ∀ x ∈ (preimageCloseds (p₃ ≫ p₂ ≫ p₁) (Z ⊔ E) : Set M₃), HasFFiniteResidueFieldAt M₃ x

def SecondCallCartierOffZ : Prop :=
  StrictLogResolutionTheorem.{u} → BlowupExistenceTheorem.{u} → BlowupChartsTheorem.{u} →
    BlowupProperTheorem.{u} →
    ∀ (M : Scheme.{u}) (E X Z : Closeds M), EmbeddedSetting M E X Z →
    ∀ (M₁ M₂ M₃ : Scheme.{u}) (a₁ : M.IdealSheafData) (p₁ : M₁ ⟶ M) (a₂ : M₁.IdealSheafData) (p₂ : M₂ ⟶ M₁)
      (a₃ : M₂.IdealSheafData) (p₃ : M₃ ⟶ M₂), IsThirdStage E X Z a₁ p₁ a₂ p₂ a₃ p₃ →
    ∀ (W : Scheme.{u}) (p₄ : W ⟶ M₃) (J₄ : M₃.IdealSheafData),
      IsStrictLogResolution (preimageCloseds (p₃ ≫ p₂ ≫ p₁) (Z ⊔ E)) J₄ p₄ →
      ∃ L : M₃.IdealSheafData, IsEffectiveCartier L ∧
        ∀ U : M₃.affineOpens, Disjoint (U.1 : Set M₃) ((p₃ ≫ p₂ ≫ p₁).base ⁻¹' (Z : Set M)) →
          J₄.ideal U = L.ideal U

end Together.Embedded
