import Desingularization.WeakFactorization.BoundaryReductions
import Desingularization.WeakFactorization.SchemeModels.SchemeRealizationConditions
import Desingularization.WeakFactorization.MonomialTowers.BlowupTowers
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

namespace Desingularization.WeakFactorization.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.SchemeModels Desingularization.WeakFactorization.SchemeModels

universe u

noncomputable def complementIdealSheaf {Y : Scheme.{u}} (V₂ : Y.Opens) : Y.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨(V₂ : Set Y)ᶜ, V₂.isOpen.isClosed_compl⟩

def SncBoundaryOnSpace : Prop :=
  ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (K : Type u) [Field K] [Algebra k K] (Y : Scheme.{u}) [IsIntegral Y]
    [QuasiSeparatedSpace Y] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel Y k K) (V₂ : Y.Opens),
    (∀ y, IsRegularLocalRing (Y.presheaf.stalk y)) → _root_.Desingularization.LogRegularModels.IsNormalVariety M.spaceOfStalks → Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement Y V₂ →
    _root_.Desingularization.LogRegularModels.IsCoherentIdeal M.spaceOfStalks (M.idealOfIdealSheaf (complementIdealSheaf V₂)) ∧ (∀ R ∈ M.spaceOfStalks, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (M.idealOfIdealSheaf (complementIdealSheaf V₂)) R) ∧
      ∀ R ∈ M.spaceOfStalks, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (M.idealOfIdealSheaf (complementIdealSheaf V₂)) R

def SncPullbackBoundaryOnModel : Prop :=
  ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (K : Type u) [Field K] [Algebra k K] (Y : Scheme.{u}) [IsIntegral Y]
    [QuasiSeparatedSpace Y] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel Y k K) (B : Y.IdealSheafData) (X : _root_.Desingularization.LogRegularModels.Model k K) (W : Scheme.{u})
    [IsIntegral W] (M1 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K) (g : W ⟶ Y) (a : Y.IdealSheafData) (V₂ : Y.Opens),
    (∀ y, IsRegularLocalRing (Y.presheaf.stalk y)) → _root_.Desingularization.LogRegularModels.IsNormalVariety M.spaceOfStalks → SchemeBlowupRealization M B X W M1 g a →
    Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement W (g ⁻¹ᵁ V₂) → ∀ w : W, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf (complementIdealSheaf V₂))) (M1.stalkSubalgebra w)

def SncOfRadicalEqMonomial : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K) (D D' : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (D R)),
    (∀ a, a ∈ Cd.Q ↔ ∀ i, 0 ≤ a i) → D' R ⊆ R →
    (∃ S : Finset (Fin Cd.r), _root_.Desingularization.LogRegularModels.radical R (D' R) = _root_.Desingularization.LogRegularModels.radical R {∏ i ∈ S, ((Cd.e i : Kˣ) : K)}) → _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings D' R

def SncComplementOfSnc : Prop :=
  ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (K : Type u) [Field K] [Algebra k K] (Y : Scheme.{u}) [IsIntegral Y]
    [QuasiSeparatedSpace Y] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel Y k K) (B : Y.IdealSheafData) (X : _root_.Desingularization.LogRegularModels.Model k K) (W : Scheme.{u})
    [IsIntegral W] (M1 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K) (g : W ⟶ Y) (a : Y.IdealSheafData) (V₂ : Y.Opens),
    (∀ y, IsRegularLocalRing (Y.presheaf.stalk y)) → _root_.Desingularization.LogRegularModels.IsNormalVariety M.spaceOfStalks → SchemeBlowupRealization M B X W M1 g a →
    (∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf (complementIdealSheaf V₂))) R) → Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement W (g ⁻¹ᵁ V₂)

def BlowupStepOfSpaceStep : Prop :=
  ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (K : Type u) [Field K] [Algebra k K] (Y : Scheme.{u}) [IsIntegral Y]
    (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel Y k K) (B : Y.IdealSheafData) (V₂ : Y.Opens) (X C : _) (W W' : Scheme.{u}) [IsIntegral W]
    [IsIntegral W'] (M1 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K) (M2 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W' k K) (g : W ⟶ Y) (g' : W' ⟶ Y) (a a' : Y.IdealSheafData),
    (∀ y, IsRegularLocalRing (Y.presheaf.stalk y)) → _root_.Desingularization.LogRegularModels.IsNormalVariety M.spaceOfStalks → _root_.Desingularization.LogRegularModels.IsNormalVariety X → IsRegularSpace X → IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) →
    IsPermissibleCenter X (_root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf (complementIdealSheaf V₂))) C →
    Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X (_root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf B)) C →
    SchemeBlowupRealization M B X W M1 g a → SchemeBlowupRealization M B (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) W' M2 g' a' →
    ∃ π : W' ⟶ W, π ≫ g = g' ∧
      Desingularization.WeakFactorization.IsPermissibleBlowup π (g.base ⁻¹' (B.support : Set Y)) (g ⁻¹ᵁ V₂)

def IdealOfMul : Prop :=
  ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (K : Type u) [Field K] [Algebra k K] (Y : Scheme.{u}) [IsIntegral Y]
    [QuasiSeparatedSpace Y] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel Y k K) (A A' : Y.IdealSheafData),
    ∀ R ∈ M.spaceOfStalks, M.idealOfIdealSheaf (A * A') R = Desingularization.SemistableReduction.BallPresentations.mulIdeal (M.idealOfIdealSheaf A) (M.idealOfIdealSheaf A') R

end Desingularization.WeakFactorization.SchemeModels
