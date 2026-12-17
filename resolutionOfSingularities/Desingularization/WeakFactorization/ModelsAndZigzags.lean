import Desingularization.NormalizedBlowupModels.ToricLogRegularity
import Desingularization.LogResolution.RegularSystemMonomials.PrincipalStages
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def IsRegularSpace (X : _root_.Desingularization.LogRegularModels.Model k K) : Prop := ∀ R ∈ X, IsRegularLocalRing R

def idealAt (R : Subalgebra k K) (C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Ideal R := Ideal.span {x : R | (x : K) ∈ C R}

def IsRegularCenter (X : _root_.Desingularization.LogRegularModels.Model k K) (C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  _root_.Desingularization.LogRegularModels.IsCoherentIdeal X C ∧ ∀ R ∈ X, C R ⊆ R ∧ ((1 : K) ∈ C R ∨
    ((idealAt R C).IsPrime ∧ IsRegularLocalRing (R ⧸ idealAt R C)))

def IsPermissibleCenter (X : _root_.Desingularization.LogRegularModels.Model k K) (D C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  IsRegularCenter X C ∧ ∀ R ∈ X, (1 : K) ∉ C R → ∃ Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (D R), (∀ a, a ∈ Cd.Q ↔ ∀ i, 0 ≤ a i) ∧
    ∃ (S : Finset (Fin Cd.r)) (T : Finset (Fin Cd.c)),
      C R = _root_.Desingularization.LogRegularModels.spanIn R ((fun i => ((Cd.e i : Kˣ) : K)) '' (S : Set (Fin Cd.r)) ∪ Cd.y '' (T : Set (Fin Cd.c)))

def IsModel (Y : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (X : _root_.Desingularization.LogRegularModels.Model k K) : Prop :=
  ∃ J : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y J ∧ Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem Y π J ∧ X = _root_.Desingularization.LogRegularModels.normalizedBlowup Y J

def ZigzagStep (Y : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (X X' : _root_.Desingularization.LogRegularModels.Model k K) : Prop :=
  IsModel Y π X ∧ IsModel Y π X' ∧ IsRegularSpace X ∧ IsRegularSpace X' ∧
    ((∃ C, IsRegularCenter X C ∧ Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X (_root_.Desingularization.LogRegularModels.pullback Y π) C ∧ X' = _root_.Desingularization.LogRegularModels.normalizedBlowup X C) ∨
     (∃ C, IsRegularCenter X' C ∧ Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X' (_root_.Desingularization.LogRegularModels.pullback Y π) C ∧ X = _root_.Desingularization.LogRegularModels.normalizedBlowup X' C))

def Zigzag (Y : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : _root_.Desingularization.LogRegularModels.Model k K → _root_.Desingularization.LogRegularModels.Model k K → Prop := Relation.ReflTransGen (ZigzagStep Y π)

theorem ZigzagStep.symm {Y : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {X X' : _root_.Desingularization.LogRegularModels.Model k K} (h : ZigzagStep Y π X X') : ZigzagStep Y π X' X := by
  obtain ⟨hX, hX', hrX, hrX', hC⟩ := h
  exact ⟨hX', hX, hrX', hrX, hC.symm⟩

theorem Zigzag.symm {Y : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {X X' : _root_.Desingularization.LogRegularModels.Model k K} (h : Zigzag Y π X X') : Zigzag Y π X' X := by
  unfold Zigzag at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.head (ZigzagStep.symm hs) ih

theorem Zigzag.trans {Y : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {X X' X'' : _root_.Desingularization.LogRegularModels.Model k K} (h : Zigzag Y π X X') (h' : Zigzag Y π X' X'') :
    Zigzag Y π X X'' := by
  exact Relation.ReflTransGen.trans h h'

def ZigzagStepWithBoundary (Y : _root_.Desingularization.LogRegularModels.Model k K) (π D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (X X' : _root_.Desingularization.LogRegularModels.Model k K) : Prop :=
  IsModel Y π X ∧ IsModel Y π X' ∧ IsRegularSpace X ∧ IsRegularSpace X' ∧
    ((∃ C, IsPermissibleCenter X (_root_.Desingularization.LogRegularModels.pullback Y D₂) C ∧ Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X (_root_.Desingularization.LogRegularModels.pullback Y π) C ∧ X' = _root_.Desingularization.LogRegularModels.normalizedBlowup X C) ∨
     (∃ C, IsPermissibleCenter X' (_root_.Desingularization.LogRegularModels.pullback Y D₂) C ∧ Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X' (_root_.Desingularization.LogRegularModels.pullback Y π) C ∧ X = _root_.Desingularization.LogRegularModels.normalizedBlowup X' C))

def ZigzagWithBoundary (Y : _root_.Desingularization.LogRegularModels.Model k K) (π D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : _root_.Desingularization.LogRegularModels.Model k K → _root_.Desingularization.LogRegularModels.Model k K → Prop := Relation.ReflTransGen (ZigzagStepWithBoundary Y π D₂)

end Desingularization.WeakFactorization
