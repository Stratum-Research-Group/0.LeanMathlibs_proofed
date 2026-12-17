import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {S : Scheme.{u}} [IsIntegral S]
noncomputable def stalkToFunctionField (x : S) : S.presheaf.stalk x ⟶ S.functionField :=
  S.presheaf.stalkSpecializes ((genericPoint_spec S).specializes (Set.mem_univ x))
end

structure FunctionFieldModel (S : Scheme.{u}) [IsIntegral S] (k K : Type u) [CommRing k] [Field K] [Algebra k K] where
  s : S ⟶ Spec (CommRingCat.of k)
  ft : LocallyOfFiniteType s
  qc : QuasiCompact s
  sep : IsSeparated s
  φ : S.functionField →+* K
  bij : Function.Bijective φ
  kcomp : ∀ c : k, φ ((S.presheaf.germ ⊤ (genericPoint S) trivial).hom
    (s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))) = algebraMap k K c

namespace FunctionFieldModel
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)
noncomputable def point (x : S) : Subalgebra k K :=
  Algebra.adjoin k (Set.range fun a : S.presheaf.stalk x => M.φ ((stalkToFunctionField x).hom a))
noncomputable def pointSpace : PointSpace k K := Set.range M.point
def idealOfSheaf (I : S.IdealSheafData) : IdealSheaf k K := fun R =>
  {f | ∃ x, M.point x = R ∧ f ∈ spanIn R (⋃ U : S.affineOpens, ⋃ h : x ∈ (U : S.Opens),
    (fun a => M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x h).hom a))) '' (I.ideal U : Set Γ(S, U)))}
noncomputable def closedSubsetIdeal (Z : Closeds S) : IdealSheaf k K := M.idealOfSheaf (Scheme.IdealSheafData.vanishingIdeal Z)
end FunctionFieldModel

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
def blowup (W : PointSpace k K) (J : IdealSheaf k K) : PointSpace k K :=
  {R' | ∃ R ∈ W, ∃ j ∈ J R, j ≠ 0 ∧
    R' ∈ spec (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' J R)) ∧ Dominates R' R}
def normalization (W : PointSpace k K) : PointSpace k K := {R' | ∃ R ∈ W, R' ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization R) ∧ Dominates R' R}

def trivialGrading : TorusGrading k K 0 where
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
end

def IsFunctionFieldCompatible {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
    (M : FunctionFieldModel S k K) (M' : FunctionFieldModel S' k K) (f : S' ⟶ S) : Prop :=
  ∀ (x' : S') (a : S.presheaf.stalk (f.base x')),
    M'.φ ((stalkToFunctionField x').hom ((f.stalkMap x').hom a)) = M.φ ((stalkToFunctionField (f.base x')).hom a)
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
