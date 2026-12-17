import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusFiniteRings.QuasiExcellentLocallyOfFiniteType
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CohenRingEmbeddedResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.QuasiExcellentResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CharPReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionRegularity

open AlgebraicGeometry CategoryTheory IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusFiniteFiniteType

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.RegularityUnderCompletion

theorem isQuasiExcellent_of_forall_finiteType_isQuasiExcellentRing : QuasiExcellentLocallyOfFiniteType.{u} := by
  intro O _ hO X f _ x
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  refine ⟨⟨V, hV⟩, hxV, ?_⟩
  have hft := HasRingHomProperty.appLE @LocallyOfFiniteType f inferInstance
    ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of O))⟩ ⟨V, hV⟩ (by simp)
  have hφ : ((f.appLE ⊤ V (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom).FiniteType :=
    RingHom.FiniteType.comp hft (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of O)).inv).2)
  letI : Algebra O Γ(X, V) :=
    ((f.appLE ⊤ V (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom).toAlgebra
  haveI : Algebra.FiniteType O Γ(X, V) := hφ
  exact hO _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusFiniteFiniteType
