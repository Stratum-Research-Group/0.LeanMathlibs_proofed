import Foliation.Curves.GlobalStep.CompactUnionStructureStatements

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

theorem exists_gluingSecondBlowupData_of_gluingPairData (hL2 : JoinBlowupMinDeltaPreGood.{u}) (hD3 : DeltaDifferenceEffectiveQCartier.{u}) (hL3 : DeltaDifferenceBoundedPushforwardIdeal.{u}) (hD4 : TruncatedFunctionBracketIdealsExist.{u})
    (hD5 : SecondBlowupIdealsInvertible.{u}) (hL5 : SecondBlowupOpenInBModelSameTube.{u})
    {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K) (hX : HasCoherentNonGoodLocus D X) (hW : IsFrame D X W β) (GA : GluingPairData D X W β) :
    ∃ G : GluingSecondBlowupData D X W β, G.pairData = GA := by
  obtain ⟨hi, ⟨m₀, hm₀⟩, hall⟩ := hL2 k K D X W β hX hW GA
  obtain ⟨C₀₀, hC⟩ := hall m₀ hm₀
  obtain ⟨hmm, ⟨W01, hW01⟩, ⟨a, ha⟩⟩ := hC C₀₀ le_rfl
  let GB : GluingBlowupData D X W β := ⟨GA, m₀, C₀₀, W01, a, hi, hm₀, hmm, hW01, ha⟩
  obtain ⟨⟨N, Ih, hD3'⟩, -⟩ := hD3 k K D X W β hX hW GB
  obtain ⟨⟨C, hC'⟩, -, ⟨M₀, hM⟩, hC1⟩ := hL3 k K D X W β hX hW GB N Ih hD3'
  obtain ⟨C₁, hC₁⟩ := hC1 M₀ (hM M₀ le_rfl)
  obtain ⟨⟨m, Iτ, Ib, hD4'⟩, hτ⟩ :=
    hD4 k K D X W β hX hW GB N Ih C M₀ C₁ hD3' hC' (hM M₀ le_rfl) hC₁
  obtain ⟨aT, aTp, haT, haTp⟩ := hτ m Iτ Ib hD4'
  let GC : GluingDivisorData D X W β :=
    ⟨GB, N, Ih, C, M₀, C₁, m, Iτ, Ib, aT, aTp, hD3', hC', hM M₀ le_rfl, hC₁, hD4', haT, haTp⟩
  obtain ⟨⟨m', hm'⟩, -⟩ := hD5 k K D X W β hX hW GC
  obtain ⟨-, -, -, -, J'₀, hJ⟩ := hL5 k K D X W β hX hW GC m' hm'
  exact ⟨⟨GC, m', J'₀, hm', hJ⟩, rfl⟩

theorem structureOfCompactUnion_of_sectionLemmas (hL1 : SeparatingFunctionsForCompactUnion.{u}) (hD1 : SharedPresentationsStructuresExist.{u}) (hL2 : JoinBlowupMinDeltaPreGood.{u}) (hD3 : DeltaDifferenceEffectiveQCartier.{u})
    (hL3 : DeltaDifferenceBoundedPushforwardIdeal.{u}) (hD4 : TruncatedFunctionBracketIdealsExist.{u}) (hD5 : SecondBlowupIdealsInvertible.{u}) (hL5 : SecondBlowupOpenInBModelSameTube.{u}) (hD6 : MirrorDataExist.{u})
    (hD7 : GluingIdealsExist.{u}) (hL9 : GluedModelIsStructure.{u}) : StructureOfCompactUnion.{u} := by
  intro k K _ _ _ _ D X W β hX hW Kc₀ Kc₁ h₀ h₁ W₀ V₀ W₁ V₁ s₀ s₁
  obtain ⟨-, ⟨ψ, hψQ, hψn, hψb⟩, h3⟩ := hL1 k K D X W β hX hW Kc₀ Kc₁ h₀ h₁ W₀ V₀ W₁ V₁ s₀ s₁
  obtain ⟨-, -, χ, hχQ, hχp, hχs⟩ := h3 ψ hψQ hψn hψb
  obtain ⟨GA, hK0, hK1, -⟩ := hD1 k K D X W β hX hW Kc₀ Kc₁ h₀ h₁ W₀ V₀ W₁ V₁ s₀ s₁ ψ χ hψQ hχQ hψn hψb
    (fun w hw h0 h7 => hχp w ⟨hw, h0, h7⟩) hχs
  obtain ⟨GA', hmir⟩ := (hD6 k K D X W β hX hW).1 GA
  obtain ⟨G, hG⟩ := exists_gluingSecondBlowupData_of_gluingPairData hL2 hD3 hL3 hD4 hD5 hL5 D X W β hX hW GA
  obtain ⟨G', hG'⟩ := exists_gluingSecondBlowupData_of_gluingPairData hL2 hD3 hL3 hD4 hD5 hL5 D X W β hX hW GA'
  have hm : G.pairData.IsMirror G'.pairData := by rw [hG, hG']; exact hmir
  obtain ⟨C₂, N', hD7'⟩ := (hD7 k K D X W β hX hW).1 G G' hm
  let E : GluingTwoSidedData D X W β := ⟨G, G', hm, C₂, N', hD7'⟩
  obtain ⟨-, -, -, -, -, -, Vst, hst⟩ := hL9 k K D X W β hX hW E
  have hKc : E.pairData.compactUnion = Kc₀ ∪ Kc₁ := by
    show G.pairData.compactSet₀ ∪ G.pairData.compactSet₁ = Kc₀ ∪ Kc₁
    rw [hG, hK0, hK1]
  exact ⟨E.gluedModel, Vst, hKc ▸ hst⟩

end Foliation.Curves.GlobalStep
