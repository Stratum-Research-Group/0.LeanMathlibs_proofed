import Desingularization.SemistableReduction.EquivariantFamilies.ThetaActions
import Desingularization.SemistableReduction.StableCharts.GroupFamilyTowers
import Desingularization.SemistableReduction.StableCharts.PushedInductionData
open Set IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u

def ExistsEquivariantFlowLetter : Prop := UnderStandingHypotheses.{u} fun k κ _ _ _ p =>
  ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)), Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) →
    ∀ (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ), IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K.val a 1 →
    ∀ (n : ℕ) (FF : Fin n → IsometricFamily K a), (∀ t, (FF t).IsGroupLaw) →
    ∀ (t₀ : Fin n) (j₀ : Fin N) (_ : AdditiveActionData (FF t₀) j₀),
    ∀ ω : K, (∀ g : Polynomial k, g ≠ 0 → ‖((Polynomial.aeval ω g : K) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ = 1) →
      (∀ t, (FF t).MulByParameterField ω) → (FF t₀).g ω = ω →
    ∃ (e : ℕ) (Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) e), 1 ≤ e ∧
      PreservesSameGraded Θ ∧ PreservesSameGraded Θi ∧ IsInverseAction Θ Θi ∧
      (∀ (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ z, ‖g z‖ = ‖z‖) →
        ∀ P s, IsOverValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → (∀ i, ‖s i‖ ≤ 1) →
        Θ.act ((g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp P) (fun i => g (s i)) =
          (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (Θ.act P s) ∧
        Θi.act ((g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp P) (fun i => g (s i)) =
          (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (Θi.act P s)) ∧
      (∀ P Q s s', IsOverValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → IsNear P Q → (∀ i, ‖s i‖ ≤ 1) →
        (∀ i, ‖s' i - s i‖ < 1) →
        IsNear (Θ.act P s) (Θ.act Q s') ∧ IsNear (Θi.act P s) (Θi.act Q s')) ∧
      (∀ P s c, IsOverValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → (∀ i, ‖s i‖ ≤ 1) → (∀ i, ‖c i‖ ≤ 1) →
        IsNear (Θ.act (Θ.act P s) c) (Θ.act P (s + c))) ∧
      (∀ P, IsOverValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → ∃ s, (∀ i, ‖s i‖ ≤ 1) ∧ ¬ IsNear P (Θ.act P s)) ∧
      (∀ t, (FF t).IsGradedTrivial → ∀ Q a' s Q₁ Q₂, IsOverValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) Q → (∀ i, ‖s i‖ ≤ 1) →
        (FF t).Moves true a' Q Q₁ → (FF t).Moves true a' (Θ.act Q s) Q₂ → IsNear (Θ.act Q₁ s) Q₂) ∧
      (∀ f : K, (∀ t, (FF t).MulByParameterField f) → (FF t₀).g f = f →
        ∀ P s, IsOverValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → (∀ i, ‖s i‖ ≤ 1) → Θ.act P s f = P f ∧ Θi.act P s f = P f) ∧
      ∃ D : ℕ, ∀ t, ∃ ψ : Fin e → Fin e ⊕ Fin e → Polynomial (Desingularization.AbsorbingWords.RealHahnSeries κ),
          (∀ l j i, (ψ l j).coeff i ∈ adjoinTuple K a ∧ ‖(ψ l j).coeff i‖ ≤ 1) ∧
          (∀ l j, (ψ l j).natDegree ≤ D) ∧
          (∀ l j, (ψ l (Sum.inr j)).coeff D = if l = j then 1 else 0) ∧
          ‖(Matrix.of fun l j => (ψ l (Sum.inl j)).coeff D).det‖ = 1 ∧
          ∀ z : Fin e ⊕ Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ i, ‖z i‖ ≤ 1) → (∀ l, ‖Desingularization.AbsorbingWords.characterEval p (ψ l) z‖ < 1) →
            ∀ Q₁ Q₂, (FF t).Moves true a K.val Q₁ →
              (FF t).Moves true a (Θ.act K.val fun j => z (Sum.inr j)) Q₂ →
              IsNear (Θ.act Q₁ fun j => z (Sum.inl j)) Q₂

end Desingularization.SemistableReduction.EquivariantActions

namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
universe u

open Desingularization.SemistableReduction.EquivariantActions Desingularization.AbsorbingWords in
def ExistsTowerWithRadiusBound : Prop := UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)), Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) →
  HasLocalMonomialization (normValuation _) K → IsFullValuation (normValuation _) K → HasPosCorank (normValuation _) K → ∀ (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ), IsGaussTuple (normValuation _) K.val a 1 →
  ∀ (n : ℕ) (FF : Fin n → IsometricFamily K a), (∀ t, (FF t).IsGroupLaw) → ∀ (t₀ : Fin n) (j₀ : Fin N) (_ : AdditiveActionData (FF t₀) j₀)
  (ω : K) (_ : ∀ g : Polynomial k, g ≠ 0 → ‖((Polynomial.aeval ω g : K) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ = 1)
  (_ : ∀ t, (FF t).MulByParameterField ω) (_ : (FF t₀).g ω = ω)
  (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1), (∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l)) →
  ∀ (A : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)), IsAffineModel (normValuation _) K A → ∀ S₁ : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ ψ ∈ S₁, ψ ∈ K ∧ ψ ≠ 0) →
  ∀ ρ₀ : ℝ≥0, 1 < ρ₀ → ∀ D : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ d ∈ D, d ∈ K ∧ d ≠ 0 ∧ ‖d‖₊ * ρ₀ < 1) →
  ∃ (C₁ : MonomialChart (normValuation _) K) (ρA : ℝ≥0), C₁.HasMonomialDenominatorsOver A ∧ (∀ ψ ∈ S₁, C₁.IsAdaptedMonomial ψ) ∧ 1 < ρA ∧ ρA ≤ ρ₀ ∧
    ∀ S₂ : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ ψ ∈ S₂, ψ ∈ K ∧ ψ ≠ 0) → ∃ X : ChartTowerData p K a FF ℓA, X.C₁ = C₁ ∧ X.ρA = ρA ∧ X.ρA * ‖((X.νA : K) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖₊ = 1 ∧
      (∀ d ∈ D, X.C₂.IsAdaptedMonomial (d / ((X.νA : K) : Desingularization.AbsorbingWords.RealHahnSeries κ))) ∧ 1 ≤ X.e ∧
      (∀ ψ ∈ S₂, X.C₂.IsAdaptedMonomial ψ) ∧ IsGroupLawCompatible X ∧
      ∀ f : K, (∀ t, (FF t).MulByParameterField f) → (FF t₀).g f = f → ∀ P s, IsOverValuation (normValuation _) P → (∀ i, ‖s i‖ ≤ 1) →
        X.Θ.act P s f = P f ∧ X.Θi.act P s f = P f

namespace PushedInductionDatum
section
variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]

def ExistsTowerOfNonTightLetters : Prop := ∀ [Desingularization.PerfectBaseField k] [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP k p] [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)]
  [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)], LargeField k (Desingularization.AbsorbingWords.RealHahnSeries κ) →
  ∀ {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {n : ℕ}
    (St : FormalFlowConfiguration K₀ j T N a n) (t₀ : Fin n) (j₀ : Fin N) (_ : EquivariantActions.AdditiveActionData (St.family t₀) j₀)
    (ω : adjoinTuple K₀ T) (_ : ∀ g : Polynomial k, g ≠ 0 → ‖((Polynomial.aeval ω g : adjoinTuple K₀ T) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ = 1)
    (_ : ∀ t, (St.family t).MulByParameterField ω) (_ : (St.family t₀).g ω = ω),
    FlowStabilizationCorankSucc.InductionDatumCondition K₀ T a → 0 < corank (adjoinTuple K₀ T) →
  ∀ {M : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {g : ℝ≥0} {A : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {Ψ : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ)},
    FlowStabilizationCorankSucc.AmbientDataCondition K₀ T a M g A Ψ →
    ∃ (nA : ℕ) (lA : Fin nA → Fin St.m) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (C₁ : MonomialChart (normValuation _) (adjoinTuple K₀ T)) (ρA : ℝ≥0),
      Function.Injective lA ∧ (∀ l, ¬ (St.Ax l).IsTight (St.Ax l).radius ↔ ∃ i, lA i = l) ∧
      (∀ i, IsLetterOfFamily (St.family (St.fam (lA i))) (St.par (lA i)) (ℓA i) ∧
        ∀ P s, IsOverValuation (normValuation _) P → (∀ i, ‖s i‖ ≤ 1) → ∀ (f z : adjoinTuple K₀ T), (z : Desingularization.AbsorbingWords.RealHahnSeries κ) = T (St.var (lA i)) →
          (f : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ (St.Ax (lA i)).Sg →
          HasSum (fun e => P (PowerSeries.coeff e ((St.Ax (lA i)).τ f)) * (P z * s 0) ^ e) ((ℓA i).act P s f)) ∧
      1 < ρA ∧ (∀ l, (St.Ax l).radius * ρA < 1) ∧ C₁.HasMonomialDenominatorsOver A ∧
      (∀ l (B : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)), IsAffineModel (normValuation _) (adjoinTuple K₀ T) B → ((St.Ax l).Sg : Set _) = localizationSetAtCenter (normValuation _) B →
        C₁.HasMonomialDenominatorsOver B) ∧
      ∀ E : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ x ∈ E, x ∈ adjoinTuple K₀ T ∧ x ≠ 0) →
      ∃ (X : ChartTowerData p (adjoinTuple K₀ T) a St.family ℓA) (Y : PushedValuation X), X.C₁ = C₁ ∧ X.ρA = ρA ∧
        X.ρA * ‖((X.νA : adjoinTuple K₀ T) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖₊ = 1 ∧ (∀ x ∈ E, X.C₂.IsAdaptedMonomial x) ∧
        (∀ i, X.C₂.IsAdaptedMonomial (T (St.var (lA i)) / ((X.νA : adjoinTuple K₀ T) : Desingularization.AbsorbingWords.RealHahnSeries κ))) ∧
        IsGaussTuple (normValuation _) (M ⊔ adjoinTuple (adjoinTuple K₀ T) a).val (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.append ![Y.ru] 1)
end
end PushedInductionDatum
end Desingularization.SemistableReduction.FormalFlows
