import Desingularization.LogResolution.LocalPrincipalization.SncPrincipalization
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LocalUniformization.ResolutionAndUniformization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped BigOperators
namespace Desingularization.LogResolution.SchemeModels
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u

section
variable {S : Scheme.{u}} [IsIntegral S]
noncomputable def stalkToFunctionField (x : S) : S.presheaf.stalk x ⟶ S.functionField :=
  S.presheaf.stalkSpecializes ((genericPoint_spec S).specializes (Set.mem_univ x))
end

structure FunctionFieldModel (S : Scheme.{u}) [IsIntegral S] (k K : Type u) [Field k] [Field K] [Algebra k K] where
  s : S ⟶ Spec (CommRingCat.of k)
  ft : LocallyOfFiniteType s
  qc : QuasiCompact s
  sep : IsSeparated s
  φ : S.functionField →+* K
  bij : Function.Bijective φ
  kcomp : ∀ c : k, φ ((S.presheaf.germ ⊤ (genericPoint S) trivial).hom (s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)))
    = algebraMap k K c

namespace FunctionFieldModel
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)
noncomputable def stalkImage (x : S) : Subalgebra k K :=
  Algebra.adjoin k (Set.range fun a : S.presheaf.stalk x => M.φ ((stalkToFunctionField x).hom a))
noncomputable def space : Desingularization.LogRegularModels.Model k K := Set.range M.stalkImage
def idealOfIdealSheaf (I : S.IdealSheafData) : Desingularization.LogRegularModels.IdealSheaf k K := fun R =>
  {f | ∃ x, M.stalkImage x = R ∧ f ∈ Desingularization.LogRegularModels.spanIn R (⋃ U : S.affineOpens, ⋃ h : x ∈ (U : S.Opens),
    (fun a => M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x h).hom a))) '' (I.ideal U : Set Γ(S, U)))}
end FunctionFieldModel

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
def blowupSpace (W : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Desingularization.LogRegularModels.Model k K :=
  {R' | ∃ R ∈ W, ∃ j ∈ J R, j ≠ 0 ∧
    R' ∈ Desingularization.LogRegularModels.spec (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' J R)) ∧ Desingularization.LogRegularModels.Dominates R' R}
def normalizationSpace (W : Desingularization.LogRegularModels.Model k K) : Desingularization.LogRegularModels.Model k K := {R' | ∃ R ∈ W, R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization R) ∧ Desingularization.LogRegularModels.Dominates R' R}

def rankZeroGrading : Desingularization.LogRegularModels.TorusGrading k K 0 where
  pc := fun _ => ⊤
  one := Submodule.mem_top
  mul := fun _ _ _ _ _ _ => Submodule.mem_top
  inv := fun _ _ _ => Submodule.mem_top
  indep := by
    intro i
    have : (⨆ (j : Fin 0 → ℤ) (_ : j ≠ i), (⊤ : Submodule k K)) = ⊥ := by
      simp [Subsingleton.elim _ i]
    rw [this]; exact disjoint_bot_right
  frac := fun x => ⟨x, by simp, 1, by simp, one_ne_zero, by simp⟩
end Desingularization.LogResolution.SchemeModels
