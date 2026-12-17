import Foliation.Curves.Local.Derivations.LocalTheoryComplete
import Foliation.Curves.Local.NormalModule.ChangeOfTranscendenceBasis

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

namespace DenseBlockData

variable {F : MonomialFrame K} (S : DenseBlockData F)

theorem eventuallyXPowMulMemBlockAlgebra (hS : S.IsStandard) (hc2 : 0 < S.trdeg) (C : ℝ) : S.EventuallyXPowMulMemBlockAlgebra C := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hL4, _⟩ := allStatements_of_std K F hS.standard
  exact S.eventuallyXPowMulMemBlockAlgebra_of_finiteSetInBlockRingOfFine hS hc2 hL4 C

theorem admissibleChartsExist (hS : S.IsStandard) (hc2 : 0 < S.trdeg) (C Ca : ℝ) : S.AdmissibleChartsExist C Ca := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hL4, hL5, _, hL7, _, _, hL8, _⟩ :=
    allStatements_of_std K F hS.standard
  exact S.admissibleChartsExist_of_finiteSetInBlockRingOfFine_c1L5_c1L7_existsChartWithRequirements hS hc2 hL4 hL5 hL7 hL8 C Ca

theorem blockAndBoundAfterBasisChange : S.BlockAndBoundAfterBasisChange := fun hS hc2 => by
  obtain ⟨_, _, _, _, _, _, _, _, _, hD1, _⟩ := allStatements_of_std K F hS.standard
  exact S.blockAndBoundAfterBasisChange_of_valueGroupAndRankBounds hD1 hS hc2

theorem existsBasisNearCompanion : S.ExistsBasisNearCompanion := fun hS => by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hL3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hL15, _, _, _, _, _, _, _, hB, _⟩ := allStatements_of_std K F hS.standard
  exact S.existsBasisNearCompanion' hB hL15 hL3 hS

end DenseBlockData

end Foliation.Curves.Local.NormalModule
