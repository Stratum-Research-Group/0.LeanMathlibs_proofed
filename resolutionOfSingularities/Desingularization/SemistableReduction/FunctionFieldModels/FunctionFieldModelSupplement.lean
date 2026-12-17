import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.SemistableReduction.ProjectiveResolution.ProjectiveResolutionPrimeChar
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModel
import Desingularization.Statements

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped BigOperators
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u

section
variable {S : Scheme.{u}} [IsIntegral S]
end

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
noncomputable def trivialTorusPresentation : LocalPresentation k K where
  N := 0
  τ := { toRingHom := (MvPowerSeries.C : K →+* MvPowerSeries (Fin 0) K),
          commutes' := fun c => by simp [MvPowerSeries.algebraMap_apply] }
  id0 := fun f => by simp
  T := 1
  ε := Fin.elim0
  expand_radius := by simp

noncomputable def trivialChain (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K 0) : PresentationChain F F.X where
  tor := trivialTorusPresentation
  isTor := ⟨rfl, fun i => Fin.elim0 i, rfl, fun l f _ => congrArg _ (Finset.prod_congr rfl fun i _ => Fin.elim0 i)⟩
  M := []
  πst := by simp
  rad := by simp
  commT := by simp
  comm := List.Pairwise.nil
  unit := by simp
end Desingularization.SemistableReduction.SchemeModels

