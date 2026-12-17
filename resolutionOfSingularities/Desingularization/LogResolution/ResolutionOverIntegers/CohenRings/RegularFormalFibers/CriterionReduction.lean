import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.RegularLocusCharZero
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.NagataCriterion
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers

theorem openRegularLocusOfFiniteTypeOverCompleteDVR_of_quasiExcellentOfFrobeniusFinite_of_openRegularLocusCriterion (hK : FrobeniusFiniteFiniteType.IsQuasiExcellentOfFrobeniusFinite.{u}) (hN : NagataCriterionOpenRegularLocus.{u}) : OpenRegularLocusOfFiniteTypeOverCompleteDVR.{u} := by
  intro p _ O _ _ _ _ _ _ hF B _ _ _
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  apply hN B
  intro P _
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have : Algebra.FiniteType O (B ⧸ P) := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  by_cases h0 : algebraMap O (B ⧸ P) π = 0
  · exact RegularLocusOpen.exists_isOpen_nonempty_subset_regularLocus hK p O hF (B ⧸ P) π hπ h0
  · exact RegularLocusOpen.isOpen_regularLocus_of_charZero O (B ⧸ P) π hπ h0

theorem openRegularLocusOfFiniteTypeOverCompleteDVR_of_quasiExcellentOfFrobeniusFinite (hK : FrobeniusFiniteFiniteType.IsQuasiExcellentOfFrobeniusFinite.{u}) : OpenRegularLocusOfFiniteTypeOverCompleteDVR.{u} := openRegularLocusOfFiniteTypeOverCompleteDVR_of_quasiExcellentOfFrobeniusFinite_of_openRegularLocusCriterion hK nagataCriterionOpenRegularLocus

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
