import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.Domination
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace LocalPoints

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

instance instIsLocalRingPoint (x : S) : IsLocalRing (M.point x) :=
  IsLocalRing.of_surjective' (StalkImages.stalkEquivPoint M x).toRingHom (StalkImages.stalkEquivPoint M x).surjective

end LocalPoints

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.LocalPoints

theorem pointIsLocal (k : Type u) [CommRing k] : PointIsLocal k := by
  intro K _ _ _ S _ M x
  exact mem_spec_self (M.point x)

theorem dominatesUniquePoint_of_valuationRingDominatesUniquePoint (k : Type u) [CommRing k] (hSep : ValuationRingDominatesUniquePoint k) : DominatesUniquePoint k := by
  intro K _ _ _ S _ M O x y hO hx hy
  have := isLocalRing_of_mem_spec_self O hO
  obtain ⟨V, hV, hVO⟩ := exists_valuationSubalgebra_dominates O
  exact hSep K S M x y V hV (dominates_trans hVO hx) (dominates_trans hVO hy)

theorem compatibleComp (k : Type u) [CommRing k] : CompatibleComp k := by
  intro K _ _ _ S S' S'' _ _ _ M M' M'' f g hf hg x'' a
  have h1 := hg x'' ((f.stalkMap (g.base x'')).hom a)
  have h2 := hf (g.base x'') a
  rw [Scheme.Hom.stalkMap_comp]
  exact h1.trans h2
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels
