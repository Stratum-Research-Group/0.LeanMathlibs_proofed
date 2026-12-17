import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.EquivariantBoundaryModels.EquivariantBoundaryLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.QuasiProjectiveFiniteType
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FlatSeparatedModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.VanishingIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupLocalizedIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StrictNormalCrossingsRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FinitenessOfNormalization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

theorem finiteTypeSeparatedOfQuasiProjective (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] : FiniteTypeSeparatedOfQuasiProjective.{u} Λ := by
  intro X f ⟨N, j, hj, hjf⟩
  have := Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceProper.isProper_projectiveSpace_toSpec Λ N
  have := ProjectiveSpace.noetherianSpace_projectiveSpaceOfDim Λ N
  have : TopologicalSpace.NoetherianSpace X := j.isEmbedding.isInducing.noetherianSpace
  subst hjf
  exact ⟨inferInstance, inferInstance, inferInstance⟩

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LogRegularFrames in
theorem closedSubsetIdealOfSubsetZeroLocusPrime (Λ : Type u) [CommRing Λ] (p : ℕ) [Fact p.Prime] (hp0 : (p : Λ) ≠ 0) :
    ClosedSubsetIdealOfSubsetZeroLocusPrime.{u} Λ p := by
  intro K _ _ _ S _ M Z hZ
  refine ⟨?_, fun x => natCast_mem_closedSubsetIdeal M p Z hZ x, ?_⟩
  · intro h
    obtain ⟨U, hxU⟩ := exists_affineOpens_mem (genericPoint S)
    have hmem := natCast_mem_vanishingIdeal p Z hZ U
    rw [h] at hmem
    have h0 : (p : Γ(S, U)) = 0 := by simpa using hmem
    have hK : ((p : ℕ) : K) = 0 := by
      rw [← functionFieldHom_germ_natCast M p (genericPoint S) U hxU, h0, map_zero, map_zero, map_zero]
    have hK' : algebraMap Λ K (p : Λ) = algebraMap Λ K 0 := by
      rw [map_natCast, map_zero]
      exact hK
    exact hp0 (FaithfulSMul.algebraMap_injective _ _ hK')
  · intro x h1 hxZ
    apply not_mem_support_of_one_mem_idealOfSheaf M _ x h1
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact hxZ

namespace LocallyNoetherianModel

variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ] {K : Type u} [Field K] [Algebra Λ K]
  {S : Scheme.{u}} [IsIntegral S]

theorem isLocallyNoetherian (M : FunctionFieldModel S Λ K) : IsLocallyNoetherian S := by
  have := M.ft
  exact LocallyOfFiniteType.isLocallyNoetherian M.s

theorem isNoetherianRing_point (M : FunctionFieldModel S Λ K) (x : S) : IsNoetherianRing (M.point x) := by
  have := isLocallyNoetherian M
  exact isNoetherianRing_of_ringEquiv _ (IdealSheaves.AffineCharts.stalkEquivPoint M x)

end LocallyNoetherianModel

end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels
