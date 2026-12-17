import Foliation.Curves.GlobalStep.SecondBlowupInBModel

namespace Foliation.Curves.GlobalStep.GluingDivisorData
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem isDeltaLocalEquation_transfer_of_mem {D : Derivation k K K} {X W₁ W₂ : Model k K} (h₁ : IsNormalVariety W₁) (h₂ : IsNormalVariety W₂)
    {R : Subalgebra k K} (hR₁ : R ∈ W₁) (hR₂ : R ∈ W₂) {m : ℕ} {g : K} (hg : IsDeltaLocalEquation D X W₁ m R g) :
    IsDeltaLocalEquation D X W₂ m R g := by
  refine ⟨hg.1, fun E hE hRE => hg.2 E ⟨?_, hE.2⟩ hRE⟩
  have hspec : E ∈ spec R := ((ChartProperties.normalVarietyProperties k).gen h₂ hR₂).2 ⟨hE.1, hRE⟩
  exact (((ChartProperties.normalVarietyProperties k).gen h₁ hR₁).1 hspec).1

end

end Foliation.Curves.GlobalStep.GluingDivisorData

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep GluingDivisorData

universe u

theorem isDeltaLocalEquation_nbl_of_mem_Vle_one : ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K)
    (X W : Model k K) (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ G : GluingSecondBlowupData D X W β, ∀ R ∈ G.pairData.psiLePart 1, ∀ g₀ : K, IsDeltaLocalEquation D X G.pairData.normalizedBlowup₀ G.divisorData.tauMult R g₀ →
        IsDeltaLocalEquation D X (normalizedBlowup W G.secondModelIdeal) G.divisorData.tauMult R g₀ := by
  intro k K _ _ _ _ D X W β hX hF G R hR g₀ hg
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW := isVariety_base hX hF
  have hWs : IsNormalVariety (normalizedBlowup W G.secondModelIdeal) := (Seeing.isFrameBlowupModel_isVariety_modif hW ⟨G.secondModelIdeal, G.secondBlowupOpenInModel.1, rfl⟩).1
  have hRs : R ∈ normalizedBlowup W G.secondModelIdeal := G.secondBlowupOpenInModel.2.1.1 (Or.inr hR)
  have hR₀ : R ∈ G.pairData.normalizedBlowup₀ := (isOpenIn_structureSpace₀ G.pairData).1 (vle_subset_structureSpace₀ G.pairData 1 hR)
  exact isDeltaLocalEquation_transfer_of_mem (isVariety_normalizedBlowup₀ hX hF G.pairData) hWs hR₀ hRs hg

end Foliation.Curves.GlobalStep
