import Desingularization.WeakFactorization.ChamberChain.ChamberChains
import Desingularization.SemistableReduction.SchemeModels.ModelProperties
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

namespace Desingularization.WeakFactorization.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.SchemeModels

universe u

def BlowupEqNormalizedBlowup : Prop :=
  ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (C : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
    _root_.Desingularization.LogRegularModels.IsNormalVariety X → IsRegularSpace X → IsRegularCenter X C → (∃ R ∈ X, (1 : K) ∉ C R) → Desingularization.SemistableReduction.SchemeModels.blowup X C = _root_.Desingularization.LogRegularModels.normalizedBlowup X C

def CartierAtPoint : Prop :=
  ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (K : Type u) [Field K] [Algebra k K] (Y W : Scheme.{u}) [IsIntegral Y]
    [IsIntegral W] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel Y k K) (M1 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K) (g : W ⟶ Y) (a : Y.IdealSheafData),
    Desingularization.SemistableReduction.SchemeModels.IsCompatible M M1 g → (∀ w, _root_.Desingularization.LogRegularModels.Dominates (M1.stalkSubalgebra w) (M.stalkSubalgebra (g.base w))) →
    (∀ w, ∃ f : K, f ≠ 0 ∧ _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf a) (M1.stalkSubalgebra w) = _root_.Desingularization.LogRegularModels.spanIn (M1.stalkSubalgebra w) {f}) →
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (a.comap g)

def RegularSubscheme : Prop :=
  ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (K : Type u) [Field K] [Algebra k K] (W : Scheme.{u}) [IsIntegral W]
    (M1 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K) (C : W.IdealSheafData),
    IsRegularCenter M1.spaceOfStalks (M1.idealOfIdealSheaf C) → Desingularization.WeakFactorization.IsRegularScheme C.subscheme

structure SchemeBlowupRealization {k K : Type u} [Field k] [Field K] [Algebra k K] {Y : Scheme.{u}} [IsIntegral Y] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel Y k K)
    (B : Y.IdealSheafData) (X : _root_.Desingularization.LogRegularModels.Model k K) (W : Scheme.{u}) [IsIntegral W] (M1 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K) (g : W ⟶ Y)
    (a : Y.IdealSheafData) : Prop where
  blowup : Desingularization.Blowup.IsBlowupAlongIdealSheaf g a
  support : (a.support : Set Y) ⊆ B.support
  compatible : Desingularization.SemistableReduction.SchemeModels.IsCompatible M M1 g
  dominates : ∀ w, _root_.Desingularization.LogRegularModels.Dominates (M1.stalkSubalgebra w) (M.stalkSubalgebra (g.base w))
  points : ∀ w, M1.stalkSubalgebra w ∈ X
  principal : ∀ R ∈ X, ∃ f : K, f ≠ 0 ∧ _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf a) R = _root_.Desingularization.LogRegularModels.spanIn R {f}
  proper : IsProper g

def SchemeOfModel : Prop :=
  ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (K : Type u) [Field K] [Algebra k K] (Y : Scheme.{u}) [IsIntegral Y]
    (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel Y k K) (B : Y.IdealSheafData) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
    (∀ y, IsRegularLocalRing (Y.presheaf.stalk y)) → B ≠ ⊥ → _root_.Desingularization.LogRegularModels.IsNormalVariety M.spaceOfStalks → _root_.Desingularization.LogRegularModels.IsCoherentIdeal M.spaceOfStalks J →
    Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem M.spaceOfStalks (M.idealOfIdealSheaf B) J → IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup M.spaceOfStalks J) →
    ∃ (W : Scheme.{u}) (_ : IsIntegral W) (M1 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K) (g : W ⟶ Y) (a : Y.IdealSheafData),
      SchemeBlowupRealization M B (_root_.Desingularization.LogRegularModels.normalizedBlowup M.spaceOfStalks J) W M1 g a

def SchemeStep : Prop :=
  ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (K : Type u) [Field K] [Algebra k K] (Y : Scheme.{u}) [IsIntegral Y]
    (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel Y k K) (B : Y.IdealSheafData) (X C : _) (W W' : Scheme.{u}) [IsIntegral W] [IsIntegral W']
    (M1 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K) (M2 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W' k K) (g : W ⟶ Y) (g' : W' ⟶ Y) (a a' : Y.IdealSheafData),
    _root_.Desingularization.LogRegularModels.IsNormalVariety M.spaceOfStalks → _root_.Desingularization.LogRegularModels.IsNormalVariety X → IsRegularSpace X → IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) → IsRegularCenter X C →
    Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X (_root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf B)) C →
    SchemeBlowupRealization M B X W M1 g a → SchemeBlowupRealization M B (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) W' M2 g' a' →
    ∃ π : W' ⟶ W, π ≫ g = g' ∧ Desingularization.WeakFactorization.IsBlowupAtRegularCenter π (g.base ⁻¹' (B.support : Set Y))

def SpaceToScheme : Prop := WeakFactorizationOfSpaces.{u} → Desingularization.WeakFactorization.WeakFactorization.{u}

end Desingularization.WeakFactorization.SchemeModels
