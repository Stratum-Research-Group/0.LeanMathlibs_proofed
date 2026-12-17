import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.PushedInductionData
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
def BallMoveTransfer (dir : Bool) : Prop := ∀ [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], LargeField k Ω →
  ∀ {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
    {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} (X : ChartTowerData p K a FF ℓA) (i : Fin nA) (A : FormalFlow K) (z : K),
    (∀ P s, IsOverValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ (f : K), (f : Ω) ∈ A.Sg →
      HasSum (fun e => P (PowerSeries.coeff e (A.τ f)) * (P z * s 0) ^ e) ((ℓA i).act P s f)) →
    (∃ B₀ : Subalgebra k Ω, IsAffineModel (normValuation Ω) K B₀ ∧ (A.Sg : Set Ω) = localizationSetAtCenter (normValuation Ω) B₀ ∧ X.C₁.HasMonomialDenominatorsOver B₀) →
    X.C₂.IsMonomial (z : Ω) → ‖(z : Ω)‖₊ * X.ρA < 1 → X.ρA * ‖((X.νA : K) : Ω)‖₊ = 1 →
    (∃ zν : chartSubring X.C₂, ((zν : K) : Ω) * ((X.νA : K) : Ω) = z) →
  ∀ (F : IntermediateField k Ω) (R : MonomialChart (normValuation Ω) F) (emb : K →ₐ[k] Ω) (Zs : Set Ω) (A' : FormalFlow F),
    (∀ f : K, (f : Ω) ∈ X.C₂.R → emb f ∈ R.R ∧ (‖(f : Ω)‖ < 1 → ‖emb f‖ < 1)) →
    (∀ f : K, X.C₂.IsMonomial (f : Ω) → R.IsMonomial (emb f) ∧ ‖emb f‖ = ‖(f : Ω)‖) →
    (∀ (f g : K) (f' : F) (e : ℕ), (g : Ω) = A.coeff e f → (f' : Ω) = emb f → A'.coeff e f' = emb g) →
    (A'.Sg : Set Ω) = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f : K => emb f) '' {f | (f : Ω) ∈ A.Sg}) ⊔ Algebra.adjoin k Zs) →
    (∀ f' : F, (f' : Ω) ∈ Zs → A'.τ f' = PowerSeries.C f') → (A'.Sg : Set Ω) ⊆ R.R → Zs ⊆ R.R →
  ∀ (zR ez : R.R) (π π' : R.R →ₐ[k] Ω) (c c'' : Ω), (ez : Ω) = emb z → InUnitBall (normValuation Ω) R.R R.x π →
    InUnitBall (normValuation Ω) R.R R.x π' → ‖c‖₊ ≤ X.ρA → π zR * c'' = π ez * c →
    if dir then (IsFlowTranslate k Ω A' zR c'' Zs π π' → IsOneParameterTranslate X i c (fun f => emb f) Zs π π')
    else (IsOneParameterTranslate X i c (fun f => emb f) Zs π π' → IsFlowTranslate k Ω A' zR c'' Zs π π')
end Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
