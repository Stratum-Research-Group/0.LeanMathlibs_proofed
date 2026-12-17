import Foliation.AllRanks.Global.Stages.NextSystemAssembly
import Foliation.AllRanks.Global.Stages.ValuativeDominationStatements

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def NormalizedBlowupPointsNormal (Good : CoverGoodness k E) : Prop :=
  ∀ (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K)
    (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K) (sys : StageSystem K CS n) (v : List ℚ)
    (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K),
    StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c →
    ∀ R ∈ normalizedBlowup Yi c, IsLocalRing R ∧ IsIntegrallyClosed R ∧ IsFractionRing R K

def NewChartFractionFieldFinite (Good : CoverGoodness k E) : Prop :=
  ∀ (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K)
    (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K) (sys : StageSystem K CS n) (v : List ℚ)
    (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K),
    StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c → ∀ sys' : StageSystem K CS n, ConstructedNextSystem K P X π Yi sys v j e c sys' →
    ∀ a', (∀ x : K, (x : E) ∈ IntermediateField.adjoin k (sys'.chart K a' : Set E)) ∧
      FiniteDimensional K (IntermediateField.adjoin K (sys'.chart K a' : Set E))

theorem nextPrimesOverPointPaired_of_existsFibrePrimeOverCentres (Good : CoverGoodness k E) (hDZ : ExistsFibrePrimeOverCentres.{u}) (hZ : NextLocalRingsFromIntegralClosure Good) (hN : NormalizedBlowupPointsNormal Good)
    (hF : NewChartFractionFieldFinite Good) : NextPrimesOverPointPaired Good := by
  intro K F X π V Y CS ρ n P Yi sys v j e N' c hctx sys' hb a a' Q Q' hQ hQ' R hR hlo hlo'
  obtain ⟨inst, hic, hfr⟩ := hN K F X π V Y CS P Yi sys v j e N' c hctx R hR
  have hz := hZ K F X π V Y CS P Yi sys v j e N' c hctx sys' hb
  obtain ⟨M, hM, hMe⟩ := hz a Q hQ R hR hlo
  obtain ⟨M', hM', hMe'⟩ := hz a' Q' hQ' R hR hlo'
  obtain ⟨hK1, hF1⟩ := hF K F X π V Y CS P Yi sys v j e N' c hctx sys' hb a
  obtain ⟨hK2, hF2⟩ := hF K F X π V Y CS P Yi sys v j e N' c hctx sys' hb a'
  exact @hDZ k E _ _ _ hctx.2.1 hctx.2.2.1 K hctx.2.2.2.1 R inst hic hfr (sys'.chart K a) (sys'.chart K a')
    hK1 hK2 hF1 hF2 Q Q' hQ hQ' M M' hM hM' hMe hMe'

end Foliation.AllRanks.Global.Stages

end
