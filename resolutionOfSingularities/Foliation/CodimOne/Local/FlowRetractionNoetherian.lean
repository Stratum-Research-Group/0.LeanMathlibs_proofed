import Foliation.CodimOne.Local.SlicingStatementsWithoutForm

universe u

namespace Foliation.CodimOne.Local

noncomputable section

open PowerSeries Statement Local Curves.Local.Derivations IsLocalRing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def FlowRetractionOntoDerivationKernelNoetherian : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)), IsNoetherianRing C.R →
    SlicingCompletionHypothesesWithoutForm n C hc V cmp Vh →
  let Φ := flowRetraction Vh (firstFreeParamIndex C hc)
  (∀ f g, Φ (f + g) = Φ f + Φ g) ∧ (∀ f g, Φ (f * g) = Φ f * Φ g) ∧ Φ 1 = 1 ∧
  (∀ (N : ℕ) f, f ∈ chartCompletionMaximalIdeal C ^ N → Φ f ∈ chartCompletionMaximalIdeal C ^ N) ∧
  (∀ f, Vh (Φ f) = 0) ∧ (∀ f, Φ f - f ∈ Ideal.span {MvPowerSeries.X (firstFreeParamIndex C hc)}) ∧
  (∀ f, Vh f = 0 → Φ f = f) ∧ (∀ f, Φ f = 0 ↔ f ∈ Ideal.span {(MvPowerSeries.X (firstFreeParamIndex C hc) : ChartCompletion C)}) ∧
  (∀ z : C.R, Φ (cmp z) = 0 ↔ z ∈ Ideal.span {C.freeParam ⟨0, hc⟩}) ∧
  ∀ f, Vh f = 0 → ∀ N : ℕ, ∃ z : C.R, Φ (cmp z) - f ∈ chartCompletionMaximalIdeal C ^ N

end

end Foliation.CodimOne.Local
