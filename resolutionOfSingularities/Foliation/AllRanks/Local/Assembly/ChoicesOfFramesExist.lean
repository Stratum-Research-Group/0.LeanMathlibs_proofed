import Foliation.AllRanks.Local.Assembly.LocalUniformizationFromDichotomy
import Foliation.Curves.Local.BoundedCase.InputStatementProofs
import Foliation.CodimOne.CurvesInputs.DerivationComplementStatement
import Foliation.Curves.Local.Derivations.EmbeddingIntoCompletedAlgClosure

universe u

namespace Foliation.AllRanks.Local.Assembly

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem finiteDimensional_normalSubmodule {K : IntermediateField k Ω} {F : MonomialFrame K} (hstd : IsStandardFramedSetup K F) : FiniteDimensional Ω (normalSubmodule K) := by
  have h15 : MaxThickTowerDerivationStructure K F := (omegaFacts_of_std K F hstd).maxThickTower_facts
  obtain ⟨T, hT, hTK⟩ := Curves.Local.BoundedCase.exists_maxThick_tower h15
  obtain ⟨c, hc⟩ := Curves.Local.BoundedCase.maxThickChartExists K F hstd T hT
  obtain ⟨c2, z, hzK, -, hzi, hzs⟩ := Curves.Local.BoundedCase.integralTranscendenceBasisExists K F hstd T hT hTK
  have hS : Statement.IsStandardDenseData (⟨0, T, c2, z, c⟩ : DenseBlockData F) := ⟨hstd, hT, hTK, hzK, hzi, hzs, hc⟩
  exact (CodimOne.CurvesInputs.derivationComplement_partialDerivatives_of_dFree _ hS).2.2.2.1

theorem exists_basis_normalSubmodule {K : IntermediateField k Ω} {F : MonomialFrame K} (hstd : IsStandardFramedSetup K F) :
    ∃ (c2 : ℕ) (om : Fin c2 → DerivationDual k (algClosureInCompletion K) Ω), (∀ a, om a ∈ normalSubmodule K) ∧ LinearIndependent Ω om ∧
      ∀ ω ∈ normalSubmodule K, ω ∈ Submodule.span Ω (Set.range om) := by
  haveI := finiteDimensional_normalSubmodule hstd
  let b := Module.finBasis Ω (normalSubmodule K)
  refine ⟨Module.finrank Ω (normalSubmodule K), fun a => ((b a : normalSubmodule K) : DerivationDual k (algClosureInCompletion K) Ω), fun a => (b a).2, ?_, ?_⟩
  · exact b.linearIndependent.map' (normalSubmodule K).subtype (Submodule.ker_subtype _)
  · intro ω hω
    have h1 : (⟨ω, hω⟩ : normalSubmodule K) ∈ Submodule.span Ω (Set.range b) := b.mem_span _
    have h2 := Submodule.apply_mem_span_image_of_mem_span (normalSubmodule K).subtype h1
    rw [← Set.range_comp] at h2
    exact h2

end Foliation.AllRanks.Local.Assembly

namespace Foliation.AllRanks.Local.Assembly

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.NormalModule Statement.RationalCharts Slicing Splitting LieAlgebroid

theorem frameAndHomogeneousBasesExist_of_gradedFreeTangentModule (hL1 : TangentModuleGradedFree.{u}) : FrameAndHomogeneousBasesExist.{u} := by
  intro k Ω E _ _ _ _ _ _ _ n ρ D hD hconv
  obtain ⟨-, ⟨X, al, hX⟩, -, -, np, cp, τ, e', nl, bl, dn, dl, -, hcompl, -⟩ := hL1 k Ω E n ρ D hD.1
  have hStdK : IsStandardSetup D.residueField := ⟨inferInstance, inferInstance, hD.2⟩
  obtain ⟨F, hF⟩ := exists_frame_of_isStandardSetup D.residueField hStdK
  have hstd : IsStandardFramedSetup D.residueField F := ⟨hStdK, hF⟩
  obtain ⟨c2, om, hom, hli, hsp⟩ := exists_basis_normalSubmodule hstd
  exact ⟨⟨F, X, al, e', nl, bl, c2, om⟩, ⟨hD, hconv, hstd, hX, hcompl, ⟨hom, hli, hsp⟩⟩⟩

end Foliation.AllRanks.Local.Assembly
